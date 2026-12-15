import LTF.GROWTH.Witness.Decode
import LTF.GROWTH.Witness.Short

/-! Match the fitted path to the exact synchronized trial. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOP3.Command
open LTF.E.Coded.PAQuery (Table Digit ColumnM)
open LTF.D.Internal.Supply (slots)
variable {M : Type} [Ops M] [IsPA M] {l x : M}

theorem ramp {η : Fin 33 → M} (a : Trial.Realizes η l) (f : Trial.Fits η x)
    (D : Decoded η l) : Nonempty (Ramp D.sync.toChain.series x) := by
  obtain ⟨_,hi,_,last,_,_,endAt,_,orb,used,_⟩ := a
  have large : lt (num 3) (η 30) := by
    rw [← last] at hi
    exact lt_of_lt_of_le (num_lt.mpr (by decide : 3 < 5)) (lt_succ.mp hi)
  obtain ⟨W,C,A,b⟩ := shortPath D.T
    (lt_trans (num_lt.mpr (by decide : 0 < 3)) large) f
  refine ⟨η 30,large,last,read (η 26) (η 28),?_,?_,W,C,A,?_⟩
  · rw [read_eq endAt]
    exact lt_succ_self _
  · exact firstEdge η (Laver.Arith.next slots.count) slots.w.H slots.w.s slots.w.M
      slots.B slots.X D.T D.sync.high orb.1 used
  · intro i bi
    rw [← D.head] at b
    exact b i bi

#print axioms ramp
end LTF.GROWTH.Witness
