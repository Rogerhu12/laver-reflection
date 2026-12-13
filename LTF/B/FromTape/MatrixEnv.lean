import LTF.B.FromTape.Witness

/-! Arithmetic implication requires both directions of comparison. Retain
one chosen Horn output and both directions under every common change of
names. Descending through propositional connectives keeps the same
hypothesis. Bottom is discharged independently of the binder names. -/
namespace LTF.B.FromTape.Witness.MatrixEnv
open LTF.A.Model
open Source (equal impS negS allS andS)
open LTF.B.FromTape.Syntax (Formed)
open Translate (Derives)
variable {M : Type} [Ops M] {B c l C a b x y d : M} {E : M → Prop}

def Bi (C a b : M) := Under C a b ∧ Under C b a

def bot (x : M) := negS (allS x (equal x x))

/-- Only shape requirements on the simultaneous change of names. -/
structure StructureAt (E : M → Prop) : Prop where
  bottom : ∀ d C s u, Env E d (bot d) (bot (num 0)) C s u →
    Formed C ∧ ∃ x y, s = bot x ∧ u = bot y
  join : ∀ op : M → M → M, (op = impS ∨ op = andS) → ∀ d a b x y C s u,
    Env E d (op a b) (op x y) C s u →
    ∃ i j m n, s = op i j ∧ u = op m n ∧ Env E d a x C i m ∧ Env E d b y C j n

def Aligned (E : M → Prop) (d a f : M) := ∃ v, Formed v ∧ Derives (H.pack 4 [a,d,v]) ∧
  ∀ C s u, Env E d f v C s u → Bi C s u

def Leaves (E : M → Prop) (B c l : M) := ∀ d a f,
  H.Seen B c l 1 [d,a,f] → PropositionalRows.Boundary a → Formed f → Aligned E d a f

variable [IsPA M]

private theorem underLocal (h : Under C a b) : Local [C] (impS a b) :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) (.hyp h.1)

private theorem impUnder (p : Under C x a) (q : Under C b y) :
    Under C (impS a b) (impS x y) := by
  obtain ⟨wx,wa⟩ := children p.2.1
  obtain ⟨wb,wy⟩ := children q.2.1
  have w := Syntax.imp wa wb
  have t : Local [x,impS a b,C] a := .mp (.weak _ (.weak _ (underLocal p))) (.hyp wx)
  have z : Local [x,impS a b,C] b := .mp (.weak _ (.hyp w)) t
  have v : Local [x,impS a b,C] y := .mp (.weak _ (.weak _ (underLocal q))) z
  exact ⟨p.1,Syntax.imp w (Syntax.imp wx wy),
    (Local.discharge p.1 (Local.discharge w (Local.discharge wx v))).closed⟩

private theorem Bi.neg (p : Bi C a x) : Bi C (negS a) (negS x) :=
  ⟨Under.turn p.2,Under.turn p.1⟩
private theorem Bi.imp (p : Bi C a x) (q : Bi C b y) : Bi C (impS a b) (impS x y) :=
  ⟨impUnder p.2 q.1,impUnder q.2 p.1⟩
private theorem Bi.conj (p : Bi C a x) (q : Bi C b y) : Bi C (andS a b) (andS x y) :=
  (p.imp q.neg).neg

private theorem fromBottom (w : Formed C) (x y : M) : Under C (bot x) (bot y) := by
  have a := Syntax.neg (Syntax.all x (Syntax.eqF x x))
  have b := Syntax.neg (Syntax.all y (Syntax.eqF y y))
  have t : Local [bot x,C] (bot y) := Local.explode a b
    (.leaf (Syntax.neg a) (Bottom.base x a)) (.hyp a)
  exact ⟨w,Syntax.imp a b,(Local.discharge w (Local.discharge a t)).closed⟩

theorem falseRow (st : StructureAt E) (d : M) :
    Aligned E d Bottom.bot (bot d) := by
  have w := Syntax.eqF (num 0 : M) (num 0)
  refine ⟨bot (num 0),Syntax.neg (Syntax.all (num 0) w),Translate.false_row d,?_⟩
  intro C s u env
  obtain ⟨wc,i,j,rfl,rfl⟩ := st.bottom d C s u env
  exact ⟨fromBottom wc i j, fromBottom wc j i⟩

theorem Aligned.imp (st : StructureAt E) (p : Aligned E d a x) (q : Aligned E d b y) :
    Aligned E d (A.Model.node 8 a b) (impS x y) := by
  obtain ⟨m,wm,dm,hm⟩ := p
  obtain ⟨n,wn,dn,hn⟩ := q
  refine ⟨impS m n,Syntax.imp wm wn,Translate.implication_row dm dn,?_⟩
  intro C s u env
  obtain ⟨i,j,t,r,rfl,rfl,left,right⟩ := st.join impS (.inl rfl) d x y m n C s u env
  exact (hm C i t left).imp (hn C j r right)

theorem Aligned.conj (st : StructureAt E) (p : Aligned E d a x) (q : Aligned E d b y) :
    Aligned E d (A.Model.node 9 a b) (andS x y) := by
  obtain ⟨m,wm,dm,hm⟩ := p
  obtain ⟨n,wn,dn,hn⟩ := q
  refine ⟨andS m n,Syntax.conj wm wn,Translate.conjunction_row dm dn,?_⟩
  intro C s u env
  obtain ⟨i,j,t,r,rfl,rfl,left,right⟩ := st.join andS (.inr rfl) d x y m n C s u env
  exact (hm C i t left).conj (hn C j r right)

theorem matrix (de : Definable E) (st : StructureAt E) (ok : Translate.Checked B c l)
    (leaves : Leaves E B c l) {f : M} (e : H.Seen B c l 1 [d,a,f]) (hf : Formed f) :
    Aligned E d a f := by
  let P := fun j => lt j l → ∀ p w, H.Digit B c j (H.pack 1 [d,p,w]) →
    Formed w → Aligned E d p w
  have dp : Definable P := by
    have dd := H.digit_def B c
    have dw := Syntax.formed_def (M := M)
    have dr := Translate.derives_def (M := M)
    have di := LTF.B.FromTape.derives_def (M := M)
    unfold Definable P Aligned Bi Env Under impS H.pack
    simp only [List.foldr]
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply app₂ dd
      | apply app₂ di
      | apply app₁ de
      | apply app₁ dr
      | apply app₁ dw
      | apply dp_lt
      | apply dp_eq
      | apply dp_and
      | apply dp_all
      | apply dp_ex
      | apply dp_imp
  obtain ⟨j,hj,dj⟩ := e
  suffices t : P j from t hj a f dj hf
  apply strong_induction_on j dp
  intro n ih hn p w dig hw
  obtain ⟨r,hr,step⟩ := ok n hn
  rw [H.digit_unique hr dig] at step
  have get {s y : M} (h : H.Seen B c n 1 [d,s,y]) (hy : Formed y) : Aligned E d s y := by
    obtain ⟨k,hk,dk⟩ := h
    exact ih k hk (lt_trans hk hn) s y dk hy
  have endAt (bnd : PropositionalRows.Boundary p) : Aligned E d p w :=
    leaves d p w ⟨n,hn,dig⟩ bnd hw
  rcases step.matrix with ⟨rfl,rfl⟩|⟨s,t,y,z,row⟩
  · exact falseRow st d
  rcases row with ⟨_,_,eq⟩|⟨hs,ht,eq⟩|⟨_,_,eq⟩
  · exact endAt ⟨s,t,eq.imp And.left (fun h => Or.inl h.1)⟩
  · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have h := children hw
      exact Aligned.imp st (get hs h.1) (get ht h.2)
    · have h := children (Bottom.inner hw)
      exact Aligned.conj st (get hs h.1) (get ht (Bottom.inner h.2))
  · exact endAt ⟨s,t,.inr (.inr (eq.imp And.left And.left))⟩

theorem matrices (de : Definable E) (st : StructureAt E) (ok : Translate.Checked B c l)
    (leaves : Leaves E B c l) : Matrices E B c l := by
  intro d a f e hf
  obtain ⟨v,w,t,h⟩ := matrix de st ok leaves e hf
  exact ⟨v,w,t,fun C s u env => (h C s u env).1⟩

theorem block (ok : Translate.Checked B c l) (de : Definable E)
    (root : ∀ f v, Formed f → Formed v → Env E (num 0) f v initial f v)
    (st : StructureAt E) (leaves : Leaves E B c l) (step : Openings E B c l)
    {f : M} (seen : H.Seen B c l 2 [num 0,a,f]) (wf : Formed f) :
    ∃ v, Formed v ∧ Ordinary a v ∧ Link f v :=
  Witness.block ok de root (matrices de st ok leaves) step seen wf

#check block
#print axioms block
end LTF.B.FromTape.Witness.MatrixEnv
