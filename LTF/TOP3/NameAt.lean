import LTF.TOP3.NamePattern

/-! Both signs of every finite-slot naturalness test. Either slot
choice leaves more than enough room in the outer universal code. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

private theorem slotCost (x a : M) : le (num 15) (quant x a) := by
  have low : lt (num 15 : M) (pow (num 2) (num 4)) := by
    rw [← num_pow]
    exact num_lt.mpr (by decide)
  change le (num 15) (mul (pow (num 2) (num 4)) (S (mul (num 2) (pair x (pair a (num 0))))))
  exact le_trans (le_of_lt low) (le_mul_of_pos_right _ (zero_lt_succ _))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem naturalForSmall (p₁ : lt (num 1) h) {m : Nat} (i : Fin m)
    (hc : lt (num (B.ArithGraph.natural i).body.code) d)
    (a : Load w (num i.val) x) (e : (frame L p d).Step (num 15) w z) :
    ((∃ k, x = beta k) → (signs L p v hd (num (B.ArithGraph.natural i).body.code)).pos z) ∧
    ((¬ ∃ k, x = beta k) → (signs L p v hd (num (B.ArithGraph.natural i).body.code)).neg z) := by
  rw [naturalCodeAt] at hc ⊢
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  obtain ⟨l,q,r⟩ := setSlot_ne i.val
  exact numeralBoth g hd f p₁ hc (ne l) (ne q) (ne r)
    (ne (by decide)) (ne (by decide)) (ne (by decide)) a e

theorem naturalFor (p₁ : lt (num 1) h) {m : Nat} (i : Fin m)
    (hc : lt (num (B.ArithGraph.natural i).body.code) d)
    (a : Load w (num i.val) x)
    (e : (frame L p d).Step (num (B.ArithGraph.natural i).body.code) w z) :
    ((∃ k, x = beta k) → (signs L p v hd (num (B.ArithGraph.natural i).body.code)).pos z) ∧
    ((¬ ∃ k, x = beta k) → (signs L p v hd (num (B.ArithGraph.natural i).body.code)).neg z) := by
  have low : le (num 15 : M) (num (B.ArithGraph.natural i).body.code) := by
    rw [naturalCodeAt]
    exact slotCost _ _
  obtain ⟨y,t,_,s⟩ := Frame.cut e low
  obtain ⟨yes,no⟩ := naturalForSmall g hd f p₁ i hc a t
  exact ⟨fun k => (signs L p v hd _).pos.stable s (yes k),
    fun k => (signs L p v hd _).neg.stable s (no k)⟩

#print axioms naturalFor
end LTF.TOP3.Command.Names
