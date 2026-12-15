import LTF.A.SubSupport
import LTF.H6.Names
import LTF.L1.Rows

/-! A mask selects the rows to intersect. Its value is chosen before
the input x, and the digit laws hold for all internal indices. -/
namespace LTF.TOP2.LabelCollect
open Laver.Arith LTF.A.Model
open LTF.H6.Names.Code (digit sat_digit)
open LTF.L1.Rows (rel atRel)

variable {M : Type} [Ops M] (p : Form 10) (ρ : Fin 8 → M)

def test : Form 10 :=
  .all (.imp (digit (.var 2) (.var 0)) (rel 3 p 1 0))

def All (x q : M) := ∀ z, bit q z → sat (ext x (ext z ρ)) p

theorem sat_test (x q : M) :
    sat (ext x (ext q ρ)) (test p) ↔ All p ρ x q := by
  have atIndex (z : M) :
      sat (ext z (ext x (ext q ρ))) (.imp (digit (.var 2) (.var 0)) (rel 3 p 1 0)) ↔
        (bit q z → sat (ext x (ext z ρ)) p) := by
    rw [sat,sat_digit,atRel 3] <;> rfl
  exact ⟨fun h z => (atIndex z).mp (h z),fun h z => (atIndex z).mpr (h z)⟩

variable [IsPA M]

theorem empty (x : M) : All p ρ x (num 0) :=
  fun z hz => (not_lt_zero z (Inst.bit_lt hz)).elim

theorem single (z : M) :
    ∃ q : M, ∀ x, All p ρ x q ↔ sat (ext x (ext z ρ)) p := by
  obtain ⟨q,hq⟩ := Inst.bit_insert (num 0) z
  refine ⟨q,fun x => ⟨fun h => h z ((hq z).mpr (.inr rfl)),?_⟩⟩
  intro h i hi
  rcases (hq i).mp hi with e|rfl
  · exact empty p ρ x i e
  · exact h

theorem both (q s : M) :
    ∃ t : M, ∀ x, All p ρ x t ↔ All p ρ x q ∧ All p ρ x s := by
  obtain ⟨t,ht⟩ := Inst.bit_union q s
  refine ⟨t,fun x => ?_⟩
  constructor
  · exact fun h => ⟨fun z hz => h z ((ht z).mpr (.inl hz)),
      fun z hz => h z ((ht z).mpr (.inr hz))⟩
  · exact fun h z hz => ((ht z).mp hz).elim (h.1 z) (h.2 z)

#print axioms sat_test
#print axioms empty
#print axioms single
#print axioms both
end LTF.TOP2.LabelCollect
