import LTF.GROWTH.Small.Map

/-! Bounded induction in either direction on an arbitrary PA interval. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}

theorem succMono (h : le x y) : le (S x) (S y) :=
  add_le_add_right h (num 1)

theorem succLower (h : le (S x) (S y)) : le x y :=
  le_of_not_lt (fun t => not_lt_of_le h (succ_lt_succ t))

theorem difference (h : le x y) : ∃ z, y = add x z := by
  rcases h with h|rfl
  · obtain ⟨z,e⟩ := lt_iff_add.mp h
    exact ⟨_,e⟩
  exact ⟨num 0,(add_zero _).symm⟩

theorem cancelLt (h : lt (add a x) (add a y)) : lt x y := by
  apply Classical.byContradiction
  intro bad
  exact not_lt_of_le (add_le_add_left (le_of_not_lt bad) a) h

theorem cancelLe (h : le (add a x) (add a y)) : le x y :=
  le_of_not_lt fun bad => not_lt_of_le h (add_lt_add_left bad _)

theorem reach {P : M → Prop} (df : Definable P) (base : P (num 0))
    (inc : ∀ i, lt i n → P i → P (S i)) (h : le i n) : P i := by
  refine induction_on (P := fun i => le i n → P i) i (by unfold le; definable)
    (fun _ => base) ?_ h
  intro j ih b
  have r := lt_of_lt_of_le (lt_succ_self j) b
  exact inc j r (ih (le_of_lt r))

theorem descending {P : M → Prop} (df : Definable P)
    (step : ∀ x, le x n → (∀ y, lt x y → le y n → P y) → P x)
    (h : le i n) : P i := by
  let Q := fun j => ∀ x, n = add x j → P x
  have dq : Definable Q := by unfold Q; definable
  obtain ⟨j,u⟩ := difference h
  refine strong_induction_on (P := Q) j dq ?_ i u
  intro d ih x e
  apply step x (e ▸ le_add_right x d)
  intro y xy yn
  obtain ⟨a,v⟩ := difference yn
  have t := add_lt_add_right xy a
  rw [← v,e] at t
  exact ih a (cancelLt t) y v

#print axioms descending
end LTF.GROWTH.Small
