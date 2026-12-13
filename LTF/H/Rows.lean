import LTF.H.Digit
import LTF.A.TermUnique

/-! Semantic rows of the substitution test, in any model of the shared PA.
Only the fixed-size tuple of fields uses a Lean list. The tape, references,
slot indices and terms are all internal numbers. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

def pack (k : Nat) (xs : List M) : M :=
  pair (num k) (xs.foldr pair (num 0))

abbrev Prior (M : Type) := Nat → List M → Prop

def Seen (B c i : M) : Prior M := fun k xs =>
  ∃ j, lt j i ∧ Digit B c j (pack k xs)

def DropStep (R : Prior M) (a i s : M) : Prop :=
  (i = num 0 ∧ a = s) ∨ (∃ x b j, a = pair x b ∧ i = S j ∧ R 0 [b,j,s])

def NumeralStep (R : Prior M) (v t : M) : Prop :=
  (v = num 0 ∧ t = node 1 (num 0) (num 0)) ∨
    (∃ w u, v = S w ∧ t = node 2 u (num 0) ∧ R 1 [w,u])

def Same (ks : List Nat) (t u x y z w : M) : Prop :=
  ∃ k ∈ ks, t = node k x y ∧ u = node k z w

def TermRow (R : Prior M) (a h t u : M) : Prop :=
  (∃ i, t = node 0 i (num 0) ∧
    ((lt i h ∧ u = t) ∨ (∃ j v, i = add h j ∧ (∃ s, R 0 [a,j,pair v s]) ∧ R 1 [v,u]))) ∨
  (t = node 1 (num 0) (num 0) ∧ u = t) ∨
  (∃ x y, t = node 2 x (num 0) ∧ u = node 2 y (num 0) ∧ R 2 [a,h,x,y]) ∨
  (∃ x y z w, R 2 [a,h,x,z] ∧ R 2 [a,h,y,w] ∧ Same [3,4,5] t u x y z w)

def BdStep (R : Prior M) (a h p q : M) : Prop :=
  (p = node 10 (num 0) (num 0) ∧ q = p) ∨
  (∃ x y z w,
    (Same [6,7] p q x y z w ∧ R 2 [a,h,x,z] ∧ R 2 [a,h,y,w]) ∨
    (Same [8,9] p q x y z w ∧ R 3 [a,h,x,z] ∧ R 3 [a,h,y,w]) ∨
    (Same [11,12] p q x y z w ∧ R 2 [a,h,x,z] ∧ R 3 [a,S h,y,w]))

def Step (R : Prior M) (r : M) : Prop :=
  (∃ a i s, r = pack 0 [a,i,s] ∧ DropStep R a i s) ∨
  (∃ v t, r = pack 1 [v,t] ∧ NumeralStep R v t) ∨
  (∃ a h t u, r = pack 2 [a,h,t,u] ∧ TermRow R a h t u) ∨
  (∃ a h p q, r = pack 3 [a,h,p,q] ∧ BdStep R a h p q)

def Checked (B c l : M) : Prop :=
  ∀ i, lt i l → ∃ r, Digit B c i r ∧ Step (Seen B c i) r

variable [IsPA M] {R : Prior M} {a i s h t u : M}

private theorem pair_eq {x y z w : M} : pair x y = pair z w ↔ x = z ∧ y = w :=
  ⟨pair_inj, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem Step.drop (e : Step R (pack 0 [a,i,s])) : DropStep R a i s := by
  simp [Step, pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.term (e : Step R (pack 2 [a,h,t,u])) : TermRow R a h t u := by
  simp [Step, pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.bd (e : Step R (pack 3 [a,h,t,u])) : BdStep R a h t u := by
  simp [Step, pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,st⟩ := e
  exact st

/-- Earlier references are valid even for nonstandard tapes. Only the
property of a single encoded row has to be definable. -/
theorem Checked.induct {B c l : M} (tape : Checked B c l)
    {P : M → Prop} (dp : Definable P)
    (step : ∀ (R : Prior M) (r : M), Step R r →
      (∀ k xs, R k xs → P (pack k xs)) → P r)
    {k : Nat} {xs : List M} (seen : Seen B c l k xs) : P (pack k xs) := by
  let Q := fun j => lt j l → ∀ r, Digit B c j r → P r
  have dq : Definable Q := by
    have dd := digit_def B c
    unfold Q
    definable
  obtain ⟨i,hi,hd⟩ := seen
  suffices q : Q i from q hi _ hd
  apply strong_induction_on i dq
  intro j ih hj r dr
  obtain ⟨r',dr',st⟩ := tape j hj
  have eq := digit_unique dr dr'
  subst r'
  apply step _ _ st
  rintro k' ys ⟨m,hm,dm⟩
  exact ih m hm (lt_trans hm hj) _ dm

end LTF.H
