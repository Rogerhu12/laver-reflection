import LTF.DESCENT.ActualMatrix
import LTF.I.ReadingDef
import LTF.TOP3.NumeralArithmetic

/-! The only arithmetic comparison needed on the upper interpretation
is for one bounded matrix, fixed by the original block and parameters.
It is chosen before the display. The existing origin assembly is used
unchanged. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.TOP3
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {x t b c y j d f : M}

theorem ClosedInput.unique (a : ClosedInput ρ x t b c) (h : ClosedInput ρ y j d f) :
    t = j ∧ b = d ∧ c = f ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := pair_inj (a.source.symm.trans h.source)
  have eq := Inst.cert_unique a.cert h.cert
  exact ⟨rfl,rfl,eq,by rw [a.target,h.target,eq]⟩

def Focused (ρ : Fin 6 → M) (m s t c : M) :=
  ∃ (D : Offset.Display) (C : Offset.System D (ext m (ext s ρ))) (U : World M C.level.World),
    Prepared C U ∧ (Uses (ρ 3) m → TopTests C) ∧ U.MatrixAt t c

theorem Focused.atTrial {m s : M} (data : Focused ρ m s t c)
    (ctx : SatCtx ρ (Time.localCtx r.plan)) (a : ClosedInput ρ x t b c) : AtTrial ρ m s := by
  obtain ⟨D,C,U,ready,tests,matrix⟩ := data
  refine ⟨D,C,U,ready,tests,?_⟩
  intro y q g yes
  obtain ⟨j,d,f,h⟩ := g.split
  obtain ⟨rfl,rfl,rfl,rfl⟩ := a.unique h
  exact (h.reject (hostHere ctx) g matrix (num 0) yes).elim

def MatrixSupply : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 6 → N) (z q m s x t b c : N), Need ρ z q →
    AtIndex (ρ 3) (cell z q) m s → ClosedInput ρ x t b c → Focused ρ m s t c

theorem MatrixSupply.offset (provision : MatrixSupply) : OffsetSupply := by
  intro N _ _ ρ z q m s need index
  have ctx : SatCtx ρ (Time.localCtx r.plan) :=
    (raise_iff _).mp fun _ h => need.1 _ (.tail _ (.tail _ h))
  obtain ⟨x,a,g,_⟩ := acceptedOutput ρ ctx
  obtain ⟨t,b,c,h⟩ := g.split
  exact (provision N ρ z q m s x t b c need index h).atTrial ctx h


/-! The arithmetic tuple is internal in length. Collect numerical
representatives of just its occupied slots, without a range condition on
the other objects of the upper omega. -/
namespace World
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

def DigitAt (e i n : M) : Prop :=
  ∃ u, Diagonal.Lookup e (add i (num 3)) u ∧ w.Digit n u

theorem digitAtDef (e : M) : Definable₂ (w.DigitAt e) := by
  unfold Definable₂ DigitAt
  apply dp_ex
  apply dp_and
  · exact Assignment.dpLookup (dt_const _) (dt_add (dt_var _) (dt_const _)) (dt_var _)
  apply app₂ w.digitDef <;> apply dt_var

theorem digitAtEq (k : w.NumberOps) (e i n : M) :
    w.DigitAt e i n ↔ w.value e (add i (num 3)) = k.number n := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact (w.ofLookup hu).trans (k.value h).symm
  · intro eq
    obtain ⟨u,hu⟩ := Diagonal.existsLookup e (add i (num 3))
    obtain ⟨v,hv⟩ := k.total n
    have same : w.read u = w.read v :=
      (w.ofLookup hu).symm.trans (eq.trans (k.value hv))
    obtain ⟨a,b,st,h₀,h₁⟩ := hv
    exact ⟨u,hu,a,b,st,by simpa only [same] using h₀,by simpa only [same] using h₁⟩

theorem collectDigits {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.DigitAt e i n) :
    ∃ B, ∀ i, lt i t → ∃ n, lt n B ∧ w.DigitAt e i n := by
  let P := fun j => le j t → ∃ B, ∀ i, lt i j → ∃ n, lt n B ∧ w.DigitAt e i n
  have dp : Definable P := by
    unfold Definable P
    apply dp_imp
    · unfold le
      definable
    apply dp_ex
    apply dp_all
    apply dp_imp
    · apply dp_lt <;> apply dt_var
    apply dp_ex
    apply dp_and
    · apply dp_lt <;> apply dt_var
    apply app₂ (w.digitAtDef e) <;> apply dt_var
  have start : P (num 0) := by
    intro _
    exact ⟨num 0,fun i hi => (not_lt_zero i hi).elim⟩
  have step (j : M) (ih : P j) : P (S j) := by
    intro small
    have jt := lt_of_lt_of_le (lt_succ_self j) small
    obtain ⟨B,old⟩ := ih (le_of_lt jt)
    obtain ⟨n,atJ⟩ := h j jt
    have hb : le B (add B n) := by
      have z := add_le_add_left (zero_le n) B
      rwa [add_zero] at z
    have hn : le n (add B n) := by
      have z := add_le_add_left (zero_le B) n
      rwa [add_zero,add_comm n B] at z
    refine ⟨S (add B n),?_⟩
    intro i hi
    rcases lt_succ.mp hi with prev | rfl
    · obtain ⟨v,hv,hd⟩ := old i prev
      exact ⟨v,lt_succ.mpr (le_trans (le_of_lt hv) hb),hd⟩
    · exact ⟨n,lt_succ.mpr hn,atJ⟩
  exact induction_on t dp start step (le_refl t)

theorem boundedDigits (k : w.NumberOps) (e t : M)
    (h : ∀ i, lt i t → ∃ n, w.value e (add i (num 3)) = k.number n) :
    ∃ B, ∀ i, lt i t → ∃ n, lt n B ∧ w.value e (add i (num 3)) = k.number n := by
  obtain ⟨B,hB⟩ := w.collectDigits (e := e) (t := t)
    (fun i hi => by
      obtain ⟨n,hn⟩ := h i hi
      exact ⟨n,(w.digitAtEq k e i n).mpr hn⟩)
  exact ⟨B,fun i hi => by
    obtain ⟨n,hn,atI⟩ := hB i hi
    exact ⟨n,hn,(w.digitAtEq k e i n).mp atI⟩⟩

#print axioms digitAtEq
#print axioms collectDigits
#print axioms boundedDigits

/-- The source assignment is newest-first. A source variable at index
i has level l precisely when l+(i+1)=t, as in I.Translate.terms.
The target environment is not replaced. -/
def PackedDigits (e t z : M) : Prop :=
  Drops z t (num 0) ∧ ∀ i l, add l (S i) = t →
    ∃ n, Gets z i n ∧ w.DigitAt e l n

theorem packDigits {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.DigitAt e i n) :
    ∃ z, w.PackedDigits e t z := by
  let P := fun j => le j t → ∃ z, w.PackedDigits e j z
  have dp : Definable P := by
    have dd : Definable₄ (fun x y z (_ : M) => Drops x y z) := by
      unfold Definable₄ Drops DropClosed mark bit pair S
      definable
    have gd : Definable₄ (fun x y z (_ : M) => Gets x y z) := by
      unfold Definable₄ Gets Drops DropClosed mark bit pair S
      definable
    unfold Definable P PackedDigits
    apply dp_imp
    · unfold le
      definable
    apply dp_ex
    apply dp_and
    · exact app₄ dd (dt_var 0) (dt_var 1) (dt_const _) (dt_const (num 0))
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold S
      definable
    apply dp_ex
    exact dp_and (app₄ gd (dt_var 3) (dt_var 2) (dt_var 0) (dt_const (num 0)))
      (app₂ (w.digitAtDef e) (dt_var 1) (dt_var 0))
  have start : P (num 0) := by
    intro _
    refine ⟨num 0,drops_start _,?_⟩
    intro i l eq
    rw [add_succ] at eq
    exact (succ_ne_zero _ eq).elim
  have step (j : M) (ih : P j) : P (S j) := by
    intro small
    have jt := lt_of_lt_of_le (lt_succ_self j) small
    obtain ⟨z,drop,old⟩ := ih (le_of_lt jt)
    obtain ⟨n,atJ⟩ := h j jt
    refine ⟨pair n z,drops_next n drop,?_⟩
    intro i l eq
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [add_succ,add_zero] at eq
      have same := succ_inj eq
      subst l
      exact ⟨n,gets_first n z,atJ⟩
    · rw [add_succ] at eq
      obtain ⟨v,read,hd⟩ := old i l (succ_inj eq)
      exact ⟨v,gets_next n read,hd⟩
  exact induction_on t dp start step (le_refl t)

theorem PackedDigits.slot {e t z i l n : M} (h : w.PackedDigits e t z)
    (k : w.NumberOps) (level : add l (S i) = t) (read : Gets z i n) :
    w.value e (add l (num 3)) = k.number n := by
  obtain ⟨v,read',hd⟩ := h.2 i l level
  rw [gets_unique read read']
  exact (w.digitAtEq k e l v).mp hd

theorem packValues (k : w.NumberOps) {e t : M}
    (h : ∀ i, lt i t → ∃ n, w.value e (add i (num 3)) = k.number n) :
    ∃ z, Drops z t (num 0) ∧ ∀ i l n, add l (S i) = t → Gets z i n →
      w.value e (add l (num 3)) = k.number n := by
  obtain ⟨z,hz⟩ := w.packDigits (e := e) (t := t)
    (fun i hi => by
      obtain ⟨n,hn⟩ := h i hi
      exact ⟨n,(w.digitAtEq k e i n).mpr hn⟩)
  exact ⟨z,hz.1,fun _ _ _ level read => PackedDigits.slot w hz k level read⟩

#print axioms packDigits
#print axioms PackedDigits.slot
#print axioms packValues

end World

end LTF.DESCENT

/-! Bounded part of the ordinary translation. The original PA induction
is reused with no invariant on the unbounded-prefix or result rows.
The local laws below are precisely the term and bounded-matrix fields
of I.Translate.Internal.Laws; no unrestricted omega range is asserted. -/
namespace LTF.DESCENT.BoundedReading
open LTF.A.Model LTF.I.Translate LTF.I.Translate.Internal
open LTF.I.Translate.PAInd LTF.I.Translate.Source
open Laver.Arith (Term Form Proof Context)
open LTF.B.Internal LTF.I.Program
variable {M : Type} [Ops M] [IsPA M] {R : Reading M}
variable {a b c d p q k j z : M}

structure MatrixLaws (R : Reading M) : Prop where
  var : ∀ l i j z a v, Drops a (add l (S i)) (num 0) → Fresh (add l (S i)) j z →
    Gets a i v → R.graph (bin 0 (high l) z) a z v
  zero : ∀ d j z a, Drops a d (num 0) → Fresh d j z → R.graph (emptyAt z) a z (num 0)
  succ : ∀ d j z a p v, Drops a d (num 0) → Fresh d j z → R.graph p a (high j) v →
    R.graph (succAt j z p) a z (S v)
  plus : Operation R B.ArithGraph.addition add
  times : Operation R B.ArithGraph.multiplication mul
  power : Operation R B.ArithGraph.exponentiation pow
  eq : ∀ d a p q v w, Drops a d (num 0) →
    R.graph p a (high d) v → R.graph q a (high (S d)) w →
    R.claim (relationAt 0 d p q) a (v = w)
  mem : ∀ d a p q v w, Drops a d (num 0) →
    R.graph p a (high d) v → R.graph q a (high (S d)) w →
    R.claim (relationAt 1 d p q) a (lt v w)
  imp : ∀ p q a P Q, R.claim p a P → R.claim q a Q → R.claim (bin 3 p q) a (P → Q)
  both : ∀ p q a P Q, R.claim p a P → R.claim q a Q → R.claim (conj p q) a (P ∧ Q)
  bot : ∀ a, R.claim (botCode M) a False
  all : ∀ d p q a v (P : M → Prop), Drops a d (num 0) → R.graph p a (high (S d)) v →
    (∀ i, R.claim q (pair i a) (P i)) → R.claim (allAt d p q) a (∀ i, lt i v → P i)
  ex : ∀ d p q a v (P : M → Prop), Drops a d (num 0) → R.graph p a (high (S d)) v →
    (∀ i, R.claim q (pair i a) (P i)) → R.claim (exAt d p q) a (∃ i, lt i v ∧ P i)

def boundedInv (R : Reading M) : LTF.I.Translate.PAInd.Inv M :=
  ⟨Val R, Mat R, fun _ _ _ _ => True, fun _ _ => True⟩

theorem boundedDefined (hd : Coded R) : Defined (boundedInv R) := by
  have h := hd.defined
  refine ⟨h.term,h.matrix,?_,?_⟩
  all_goals
    change DP (fun _ => True)
    simpa using (dp_eq (dt_const (num 0 : M)) (dt_const (num 0 : M)))

private theorem below {d j z : M} (h : Fresh d j z) : le d j := by
  obtain ⟨i,_,l,r⟩ := h
  exact le_of_lt (lt_of_le_of_lt l r)

private theorem left (h : le d j) : Fresh d (S (S j)) (high j) :=
  ⟨j,rfl,h,lt_trans (lt_succ_self j) (lt_succ_self _)⟩

private theorem right (h : le d j) : Fresh d (S (S j)) (high (S j)) :=
  ⟨S j,rfl,le_of_lt (lt_of_le_of_lt h (lt_succ_self j)),lt_succ_self _⟩

theorem varRule (L : MatrixLaws R) (i l j z : M) :
    Val R (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro a ha hz
  obtain ⟨v,hv⟩ := get_of_drop ha
    (lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i)))
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,hv⟩)), L.var l i j z a v ha hz hv⟩

theorem zeroRule (L : MatrixLaws R) (d j z : M) :
    Val R (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro a ha hz
  exact ⟨num 0,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩), L.zero d j z a ha hz⟩

theorem succRule (L : MatrixLaws R) (h : Val R c d (S j) (high j) p) (z : M) :
    Val R (node 2 c (num 0)) d j z (succAt j z p) := by
  intro a ha hz
  obtain ⟨v,hv,g⟩ := h a ha ⟨j,rfl,below hz,lt_succ_self _⟩
  exact ⟨S v,joinSteps hv hv (fun _ u _ => .inr (.inr ⟨u,.inl ⟨rfl,rfl⟩⟩)),
    L.succ d j z a p v ha hz g⟩

theorem plusRule (L : MatrixLaws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 3 a b) d j z (opAt B.ArithGraph.addition j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨add v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inl ⟨rfl,rfl⟩⟩⟩)),
    L.plus d j z e p q v w he hz g h⟩

theorem timesRule (L : MatrixLaws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 4 a b) d j z (opAt B.ArithGraph.multiplication j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨mul v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)),
    L.times d j z e p q v w he hz g h⟩

theorem powerRule (L : MatrixLaws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 5 a b) d j z (opAt B.ArithGraph.exponentiation j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨pow v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)),
    L.power d j z e p q v w he hz g h⟩

private theorem align {P : Prop} (h : Cell c a P) (g : R.claim p a P) :
    Cell c a (Holds c a) ∧ R.claim p a (Holds c a) := by
  refine ⟨h.canonical,?_⟩
  rw [h.truth]
  exact g

theorem eqRule (L : MatrixLaws R)
    (l : Val R a d (S (S d)) (high d) p) (r : Val R b d (S (S d)) (high (S d)) q) :
    Mat R (node 6 a b) d (relationAt 0 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (left (le_refl _))
  obtain ⟨w,hw,h⟩ := r e he (right (le_refl _))
  exact align (eqCell hv hw) (L.eq d e p q v w he g h)

theorem memRule (L : MatrixLaws R)
    (l : Val R a d (S (S d)) (high d) p) (r : Val R b d (S (S d)) (high (S d)) q) :
    Mat R (node 7 a b) d (relationAt 1 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (left (le_refl _))
  obtain ⟨w,hw,h⟩ := r e he (right (le_refl _))
  exact align (ltCell hv hw) (L.mem d e p q v w he g h)

theorem impRule (L : MatrixLaws R) (l : Mat R a d p) (r : Mat R b d q) :
    Mat R (node 8 a b) d (bin 3 p q) := by
  intro e he
  obtain ⟨hl,g⟩ := l e he
  obtain ⟨hr,h⟩ := r e he
  exact align (impCell hl hr) (L.imp p q e _ _ g h)

theorem bothRule (L : MatrixLaws R) (l : Mat R a d p) (r : Mat R b d q) :
    Mat R (node 9 a b) d (conj p q) := by
  intro e he
  obtain ⟨hl,g⟩ := l e he
  obtain ⟨hr,h⟩ := r e he
  exact align (conjCell hl hr) (L.both p q e _ _ g h)

theorem botRule (L : MatrixLaws R) (d : M) :
    Mat R (node 10 (num 0) (num 0)) d (botCode M) :=
  fun e _ => align (Source.bot e) (L.bot e)

theorem allRule (L : MatrixLaws R)
    (l : Val R a d (S (S d)) (high (S d)) p) (r : Mat R b (S d) q) :
    Mat R (node 11 a b) d (allAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (right (le_refl _))
  exact align (allCell hv (fun i => (r _ (drops_next i he)).1))
    (L.all d p q e v (fun i => Holds b (pair i e)) he g
      (fun i => (r _ (drops_next i he)).2))

theorem exRule (L : MatrixLaws R)
    (l : Val R a d (S (S d)) (high (S d)) p) (r : Mat R b (S d) q) :
    Mat R (node 12 a b) d (exAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (right (le_refl _))
  exact align (exCell hv (fun i => (r _ (drops_next i he)).1))
    (L.ex d p q e v (fun i => Holds b (pair i e)) he g
      (fun i => (r _ (drops_next i he)).2))


private theorem termAt (R : Reading M) (e : Fin 10 → M) (t d j z p : T) :
    Good (boundedInv R) (val e (value t d j z p)) ↔
    Val R (val e t) (val e d) (val e j) (val e z) (val e p) :=
  term_iff (boundedInv R) (val e t) (val e d) (val e j) (val e z) (val e p)

private theorem matAt (R : Reading M) (e : Fin 10 → M) (t d p : T) :
    Good (boundedInv R) (val e (matrix t d p)) ↔ Mat R (val e t) (val e d) (val e p) :=
  matrix_iff (boundedInv R) (val e t) (val e d) (val e p)

private theorem blkAt (R : Reading M) (e : Fin 10 → M) (k t d p : T) :
    Good (boundedInv R) (val e (block k t d p)) ↔ True :=
  block_iff (boundedInv R) (val e k) (val e t) (val e d) (val e p)

private theorem answerAt (R : Reading M) (e : Fin 10 → M) (t p : T) :
    Good (boundedInv R) (val e (nodeT 6 [t,p])) ↔ True :=
  answer_iff (boundedInv R) (val e t) (val e p)

omit [IsPA M] in
private theorem evalEx (e : Fin 10 → M) (i p : T) :
    val e (exF i p) = someAt (val e i) (val e p) := rfl

omit [IsPA M] in
private theorem evalAnd (e : Fin 10 → M) (p q : T) :
    val e (andF p q) = conj (val e p) (val e q) := rfl

omit [IsPA M] in
private theorem evalLoc (e : Fin 10 → M) (i : Nat) (x p : T) :
    val e (localize i x p) = loc i (val e x) (val e p) := rfl

omit [IsPA M] in
private theorem evalNum (e : Fin 10 → M) (k : Nat) : val e (.num k) = num k := rfl

private theorem stableBinary (R : Reading M) (tag : Nat) (g : B.ArithGraph.Ternary)
    (h : ∀ {a b d j p q}, Val R a d (S (S j)) (high j) p →
      Val R b d (S (S j)) (high (S j)) q → ∀ z, Val R (node tag a b) d j z (opAt g j z p q)) :
    Stable (Good (boundedInv R)) (binary tag g) := by
  simp only [Stable,binary,two,termAt,evalEx,evalAnd,evalLoc,evalNum]
  exact fun e l r => h (j := e 3) l r (e 4)

private theorem stableTerms (L : MatrixLaws R) (c : Clause) (hc : c ∈ terms) :
    Stable (Good (boundedInv R)) c := by
  simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => varRule L (e 0) (e 1) (e 2) (e 3)
  · simp only [fact,Stable,termAt]
    exact fun e _ _ => zeroRule L (e 6) (e 2) (e 3)
  · simp only [one,Stable,termAt]
    exact fun e l _ => succRule (j := e 2) L l (e 3)
  · exact stableBinary R 3 B.ArithGraph.addition (plusRule L)
  · exact stableBinary R 4 B.ArithGraph.multiplication (timesRule L)
  · exact stableBinary R 5 B.ArithGraph.exponentiation (powerRule L)

private theorem stableFormulas (L : MatrixLaws R) (c : Clause) (hc : c ∈ formulas) :
    Stable (Good (boundedInv R)) c := by
  simp only [formulas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Stable,fact,one,relation,bounded,two,termAt,matAt,blkAt,answerAt,
    Bool.false_eq_true,ite_true,ite_false]
  · exact fun e l r => eqRule (d := e 2) L l r
  · exact fun e l r => memRule (d := e 2) L l r
  · exact fun _ l r => impRule L l r
  · exact fun _ l r => bothRule L l r
  · exact fun e _ _ => botRule L (e 2)
  · exact fun e l r => allRule (d := e 2) L l r
  · exact fun e l r => exRule (d := e 2) L l r
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro
  · exact fun _ _ _ => True.intro


theorem matrix (L : MatrixLaws R) (hd : Coded R) {c d p : M}
    (h : Derived LTF.I.Translate.program (matrixRow c d p)) : Mat R c d p := by
  apply (matrix_iff (boundedInv R) c d p).mp
  apply horn (boundedDefined hd).good (.inl rfl) ?_ (ext (matrixRow c d p) Fin.elim0) (.var 0) h
  intro cl hc
  rcases List.mem_append.mp hc with l | r
  · exact stableTerms L cl l
  · exact stableFormulas L cl r

#print axioms boundedDefined
#print axioms matrix
end LTF.DESCENT.BoundedReading

namespace LTF.DESCENT.World
open LTF.A.Model LTF.TOP3
variable {M X : Type} [Ops M] [IsPA M] (w : World M X)

theorem sameNumerals (k : w.NumberOps) {a : I.Levels} {ρ : Fin 8 → M}
    {R : Reading a ρ w.mem} (N : R.Numbers)
    (link : ∀ d x, R.link d x ↔ w.read d = x) (i : M) :
    k.number i = N.obj i := by
  obtain ⟨q,dq,hq⟩ := N.linkDef
  let P := fun i => k.number i = N.obj i
  have test (i : M) : P i ↔ ∃ u, w.Digit i u ∧ q i u := by
    constructor
    · intro eq
      obtain ⟨u,hu⟩ := k.total i
      exact ⟨u,hu,(hq i u).mpr ((link u _).mpr ((k.value hu).symm.trans eq))⟩
    · rintro ⟨u,hu,hn⟩
      exact (k.value hu).trans ((link u _).mp ((hq i u).mp hn))
  have dp : Definable P := by
    unfold Definable
    simp only [test]
    apply dp_ex
    exact dp_and (app₂ w.digitDef (dt_var 1) (dt_var 0))
      (app₂ dq (dt_var 1) (dt_var 0))
  have base : P (num 0) := by
    apply k.ext
    intro z
    exact iff_of_false (k.first z) (N.zero z)
  have step (j : M) (h : P j) : P (S j) := by
    apply k.ext
    intro z
    have left := k.increase j z
    change k.number j = N.obj j at h
    rw [h] at left
    exact left.trans (N.succ j z).symm
  exact induction_on i dp base step

theorem numberPresentation (k : w.NumberOps)
    (adjoin : Critical.Adjoin w.mem) :
    ∃ a ρ, ∃ R : Reading (M := M) a ρ w.mem, ∃ N : R.Numbers,
      (∀ d x, R.link d x ↔ w.read d = x) ∧ ∀ i, k.number i = N.obj i := by
  obtain ⟨a,ρ,R,link⟩ := w.presentation
  obtain ⟨N⟩ := Reading.Numbers.existsAt R k.zero (fun h => k.ext _ _ h) adjoin
  exact ⟨a,ρ,R,N,link,fun i => w.sameNumerals k N link i⟩

#print axioms sameNumerals
#print axioms numberPresentation
end LTF.DESCENT.World
