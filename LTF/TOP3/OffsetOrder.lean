import LTF.TOP3.Offset
import LTF.TOP2.QuotientTransfer
import LTF.A.Arithmetic

/-!
# Downward closure and growth at internal indices

Each order condition is propagated by one fixed test. The second
induction transfers a single element across an arbitrary interval of
indices. The bounds refer to elements of the PA model.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.G.TwoLevels (Aux holds)
variable {M : Type} [Ops M] (A : Family M) {t i j : M}

def lower : Aux 2 :=
  .all 0 (.all 1 (.imp (.low 0 1) (.imp (.mem 0 1) (.low 0 0))))

def nested : Aux 1 := .all 0 (.imp (.low 0 0) (.low 1 0))

theorem readLower (i p : M) (v : Fin 2 → M) :
    holds A.edge (A.window i) A.test 0 p v lower ↔
      ∀ x y, A.cut i y → A.edge x y → A.cut i x := Iff.rfl

theorem readNested (i p : M) (v : Fin 1 → M) :
    holds A.edge (A.window i) A.test 0 p v nested ↔
      ∀ x, A.cut i x → A.cut (S i) x := Iff.rfl

def Descends (t : M) :=
  ∀ i, lt i t → A.Moves i lower (num 0) (fun _ => num 0)

structure Rises (t : M) : Prop where
  first : ∀ x, A.cut (num 0) x → A.cut (S (num 0)) x
  advance : ∀ i, lt i t → A.Moves i nested (num 0) (fun _ => num 0)

open LTF.B.Fm (setAt)
open LTF.B.ZFHelpers (span)
open LTF.G.TwoLevels (eval put)
open LTF.TOP2.Quotient.Compile (slot atSlot distinct finite)
variable {d : Nat}

theorem readFinite (i : M) (p : B.Fm) (bound : span p ≤ d) (v : Fin (d+1) → M)
    (θ : Nat → A.Tag i) (agree : ∀ k, k ≤ d → v (slot d k) = (θ k).val) :
    eval A.edge (A.cut i) v (finite d p) ↔ LTF.B.Fm.Holds (A.rel i) θ p := by
  induction p generalizing v θ with
  | eq k l =>
    rw [finite,eval,LTF.B.Fm.Holds,agree k (by simp only [span] at bound; omega),
      agree l (by simp only [span] at bound; omega)]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  | mem k l =>
    rw [finite,eval,LTF.B.Fm.Holds,agree k (by simp only [span] at bound; omega),
      agree l (by simp only [span] at bound; omega)]
    <;> rfl
  | neg p ih => exact not_congr (ih bound v θ agree)
  | imp p q ih jh =>
    simp only [span] at bound
    exact imp_congr (ih (by omega) v θ agree) (jh (by omega) v θ agree)
  | all k p ih =>
    rw [finite,eval,LTF.B.Fm.Holds]
    simp only [span] at bound
    have h (x : A.Tag i) (l : Nat) (hl : l ≤ d) :
        put v (slot d k) x.val (slot d l) = (setAt θ k x l).val := by
      by_cases e : l = k
      · subst l
        simp [put,setAt]
      · simp only [put,setAt,ite_eq_right (distinct hl (by omega : k ≤ d) e),
          ite_eq_right e]
        exact agree l hl
    constructor
    · intro f X
      exact (ih (by omega) _ _ (h X)).mp (f X.val X.property)
    · intro f x hx
      exact (ih (by omega) _ _ (h ⟨x,hx⟩)).mpr (f ⟨x,hx⟩)

variable [IsPA M]

theorem downAt (d : A.Descends t) {j : M} (hj : le j t) :
    ∀ x y, A.cut j y → A.edge x y → A.cut j x := by
  let P := fun i => le i t → ∀ x y, A.cut i y → A.edge x y → A.cut i x
  have dp : Definable P := by
    have dc := A.dc
    have de := A.de
    unfold P le
    definable
  have step : ∀ i, P i → P (S i) := by
    intro i ih hi
    have sm := lt_of_lt_of_le (lt_succ_self i) hi
    have move := d i sm
    unfold Moves at move
    rw [readLower,readLower] at move
    exact move.mp (ih (le_of_lt sm))
  exact induction_on j dp (fun _ => A.down) step hj

theorem riseAt (d : A.Rises t) {j : M} (hj : le j t) :
    ∀ x, A.cut j x → A.cut (S j) x := by
  let P := fun i => le i t → ∀ x, A.cut i x → A.cut (S i) x
  have dp : Definable P := by
    have dc := A.dc
    unfold P le S
    definable
  have step : ∀ i, P i → P (S i) := by
    intro i ih hi
    have sm := lt_of_lt_of_le (lt_succ_self i) hi
    have move := d.advance i sm
    unfold Moves at move
    rw [readNested,readNested] at move
    exact move.mp (ih (le_of_lt sm))
  exact induction_on j dp (fun _ => d.first) step hj

theorem inclAt (d : A.Rises t) {i j : M} (hi : le i j) (hj : le j (S t)) :
    ∀ x, A.cut i x → A.cut j x := by
  intro x hx
  let P := fun k => le k (S t) → le i k → A.cut k x
  have dp : Definable P := by
    have dc := A.dc
    unfold P le
    definable
  have base : P (num 0) := by
    intro _ cmp
    rcases cmp with h|h
    · exact (not_lt_zero i h).elim
    · exact h ▸ hx
  have step : ∀ k, P k → P (S k) := by
    intro k ih small cmp
    rcases cmp with g|g
    · have l := lt_of_lt_of_le (lt_succ_self k) small
      exact A.riseAt d (lt_succ.mp l) x (ih (le_of_lt l) (lt_succ.mp g))
    · exact g ▸ hx
  exact induction_on j dp base step hj hi

#print axioms downAt
#print axioms riseAt
#print axioms inclAt
end LTF.TOP3.Offset.Family
