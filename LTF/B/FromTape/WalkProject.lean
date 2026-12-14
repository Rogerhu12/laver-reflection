import LTF.B.FromTape.Walk

/-! Descending through the propositional operations and through a
witness binder. The original history projects to each child by
internal induction. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal negS impS allS andS exS)
open Translate (guardAt)
open Translate.Graph (natZ)
open Fresh (Shift)
open LTF.B.FromTape.Syntax (Formed)
open MatrixEnv (bot StructureAt)
variable {M : Type} [Ops M] [IsPA M] {d f v C s u a b x y t : M} {T : M → Prop}

theorem Run.forms (h : Run d f v C s u) (wf : Formed f) (wv : Formed v) :
    Formed s ∧ Formed u := by
  have dp : Definable₄ (fun (_ _ a b : M) => Formed a ∧ Formed b) := by
    have df := Syntax.formed_def (M := M)
    unfold Definable₄
    exact dp_and (app₁ df (dt_var 2)) (app₁ df (dt_var 3))
  refine h.fold dp ⟨wf,wv⟩ ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ r w
  exact ⟨r.view.2.2.1,w.view.2.2.1⟩

private theorem pull {op : M → M → M} (hop : op = impS ∨ op = andS)
    (h : Shift x t (op a b) s) :
    ∃ m n, s = op m n ∧ Shift x t a m ∧ Shift x t b n := by
  rcases hop with rfl|rfl
  · exact Change.pullImp h
  · exact Change.pullConj h

private theorem dtOp {op : M → M → M} (hop : op = impS ∨ op = andS)
    {n : Nat} {g h : (Fin n → M) → M} (dg : DT g) (dh : DT h) :
    DT (fun e => op (g e) (h e)) := by
  rcases hop with rfl|rfl
  · unfold impS H.pack
    simp only [List.foldr]
    repeat' first | assumption | apply dt_const | apply dt_pair
  · unfold andS impS negS H.pack
    simp only [List.foldr]
    repeat' first | assumption | apply dt_const | apply dt_pair

theorem Run.join {op : M → M → M} (hop : op = impS ∨ op = andS)
    (h : Run d (op a b) (op x y) C s u) :
    ∃ i j m n, s = op i j ∧ u = op m n ∧ Run d a x C i m ∧ Run d b y C j n := by
  let P := fun k D g q =>
    ∃ i j m n, g = op i j ∧ q = op m n ∧ Run k a x D i m ∧ Run k b y D j n
  have dp : Definable₄ P := by
    have dr := run_def a x
    have dw := run_def b y
    unfold Definable₄ P
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dtOp hop
      | apply app₄ dr
      | apply app₄ dw
      | apply dp_eq
      | apply dp_and
      | apply dp_ex
  refine h.fold dp ⟨a,b,x,y,rfl,rfl,Run.start _ _,Run.start _ _⟩ ?_
  intro k D g q t j r w p fc small lo bound hs hu
  obtain ⟨a',b',x',y',rfl,rfl,left,right⟩ := p
  obtain ⟨m,n,rfl,hm,hn⟩ := pull hop hs
  obtain ⟨l,i,rfl,hl,hi⟩ := pull hop hu
  exact ⟨m,n,l,i,rfl,rfl,left.extend fc small lo bound hm hl,
    right.extend fc small lo bound hn hi⟩

private theorem fixed (x t i : M) : Change.Result x t (bot i) (bot i) := by
  apply Change.Result.neg
  apply Change.Result.same
  intro e
  have g : Source.Change x t i i := .inr ⟨e,rfl⟩
  exact Change.Result.eqF g g

theorem Run.bottom (h : Run d (bot x) (bot y) C s u) : s = bot x ∧ u = bot y := by
  have dp : Definable₄ (fun (_ _ a b : M) => a = bot x ∧ b = bot y) := by
    unfold Definable₄
    definable
  refine h.fold dp ⟨rfl,rfl⟩ ?_
  intro i D a b t j r w p _ _ _ _ hs hu
  obtain ⟨rfl,rfl⟩ := p
  exact ⟨fixed i t x r hs,fixed (add i (num 3)) t y w hu⟩

theorem logic : StructureAt (E T) := by
  constructor
  · intro d C s u h
    have run := env.mp h
    exact ⟨run.context,d,num 0,run.bottom⟩
  · intro op hop d a b x y C s u h
    obtain ⟨i,j,m,n,e,z,p,q⟩ := (env.mp h).join hop
    exact ⟨i,j,m,n,e,z,env.mpr p,env.mpr q⟩

private theorem pullSource {i r : M} (hi : lt i d)
    (h : Shift i t (exS d (andS (natZ d (S d)) f)) r) :
    ∃ m, r = exS d (andS (natZ d (S d)) m) ∧ Shift i t f m := by
  have ne := Ne.symm (Change.diff hi)
  obtain ⟨_,rfl,body⟩ := Change.pullEx ne h
  obtain ⟨p,m,rfl,hp,hm⟩ := Change.pullConj body
  have keep : Source.Change i t d d := .inr ⟨ne,rfl⟩
  have e := Change.Result.natural keep (lt_trans hi (lt_succ_self _)) p hp
  exact ⟨m,by rw [e],hm⟩

private theorem pullTarget {i r : M} (hi : lt i d)
    (h : Shift (add i (num 3)) t (exS (add d (num 3)) (andS (guardAt d) v)) r) :
    ∃ m, r = exS (add d (num 3)) (andS (guardAt d) m) ∧ Shift (add i (num 3)) t v m := by
  have ne := Ne.symm (Change.diff (add_lt_add_right hi (num 3)))
  obtain ⟨_,rfl,body⟩ := Change.pullEx ne h
  obtain ⟨p,m,rfl,hp,hm⟩ := Change.pullConj body
  have keep : Source.Change (add i (num 3)) t (add d (num 3)) (add d (num 3)) :=
    .inr ⟨ne,rfl⟩
  have nz : num 0 ≠ add i (num 3) :=
    Change.diff (lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 3)) (le_add_left _ _))
  have e : p = guardAt d := Change.Result.localize keep nz p hp
  exact ⟨m,by rw [e],hm⟩

theorem Run.binder (h : Run d (exS d (andS (natZ d (S d)) f))
    (exS (add d (num 3)) (andS (guardAt d) v)) C s u) :
    ∃ e q, s = exS d (andS (natZ d (S d)) e) ∧
      u = exS (add d (num 3)) (andS (guardAt d) q) ∧ Run d f v C e q := by
  let P := fun i D g b => le i d → ∃ e q,
    g = exS d (andS (natZ d (S d)) e) ∧
    b = exS (add d (num 3)) (andS (guardAt d) q) ∧ Run i f v D e q
  have dp : Definable₄ P := by
    have dr := run_def f v
    unfold Definable₄ P le exS andS allS impS negS H.pack
    simp only [List.foldr]
    repeat' first
      | apply dt_var
      | apply dt_const
      | apply dt_pair
      | apply app₄ dr
      | apply dp_eq
      | apply dp_lt
      | apply dp_or
      | apply dp_and
      | apply dp_imp
      | apply dp_ex
  suffices r : P d C s u from r (le_refl _)
  refine h.fold dp (fun _ => ⟨f,v,rfl,rfl,Run.start _ _⟩) ?_
  intro i D g b t j r w p fc small lo bound hs hu below
  have hi := lt_of_lt_of_le (lt_succ_self i) below
  obtain ⟨e,q,rfl,rfl,prev⟩ := p (.inl hi)
  obtain ⟨m,rfl,hm⟩ := pullSource hi hs
  obtain ⟨n,rfl,hn⟩ := pullTarget hi hu
  exact ⟨m,n,rfl,rfl,prev.extend fc small lo bound hm hn⟩

theorem start (f v : M) (_ : Formed f) (_ : Formed v) :
    Env (E T) (num 0) f v initial f v := env.mpr (Run.start f v)

theorem lifts (B c l : M) : LiftEnv (E T) B c l := by
  intro d j a f v _ _ wf _ wv C s u e
  have h := env.mp e
  obtain ⟨m,n,rfl,rfl,prev⟩ := h.binder
  have wt := Syntax.conj (Translate.guardAt_formed d) wv
  obtain ⟨p,q⟩ := h.forms (Syntax.ex _ wf) (Syntax.ex _ wt)
  refine ⟨m,n,rfl,rfl,Bottom.inner (Bottom.body (Bottom.inner p)),
    Bottom.inner (Bottom.body (Bottom.inner q)),?_⟩
  intro t r w fs ft fc hs hu
  obtain ⟨small,bound⟩ := Change.guardBounds (x := d) (y := add d (num 3))
    (a := S d) (e := m) (q := n) fs ft
  exact env.mpr (prev.extend fc small (lt_succ_self d) bound hs hu)

theorem descends {B c l : M} (ok : Translate.Checked B c l) :
    Descend (E T) B c l := (lifts B c l).descend ok

#check logic
#print axioms logic
#check descends
#print axioms descends
end LTF.B.FromTape.Witness.Walk
