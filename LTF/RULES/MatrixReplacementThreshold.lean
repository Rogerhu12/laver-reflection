import LTF.RULES.MatrixReplacementTime
import LTF.RULES.MatrixRouteBudget

/-! The width-based replacement interval has an exact peak threshold.
Below six, a sharper sufficient estimate for the same interval cannot
help: its real Blank clock would already contradict readyGrowth.
This does not exclude a smaller formula-specific or initial-point cost. -/
namespace LTF.RULES.MatrixReplacementTime
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command LTF.TOP3.Command.Age
open Syntax
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {p q d : M}

theorem rateMono (small : le p q) : le (rateAt p) (rateAt q) := by
  unfold rateAt width
  exact mul_le_mul_left
    (pow_le_pow_two (Wire.succMono (Wire.plusMono small small))) (num 3)

theorem readyPeak (clock : Stack.Ready (limit d) (S (peak d)) (rate d)) :
    le (num 6) (peak d) := by
  apply le_of_not_lt
  intro small
  rw [numeral 5] at small
  have upper := lt_succ.mp small
  rcases zero_or_succ (peak d) with equal | ⟨i,equal⟩
  · obtain ⟨x,y,_,start,finish,walk⟩ := clock
    have bound := Stack.short start finish walk
    have positive : lt (num 0) (rate d) :=
      mul_pos (num_lt.mpr (by decide : 0 < 3)) (two_pow_pos _)
    have zero : limit d = num 0 := by rw [limit,equal,add_zero,Syntax.start]
    rw [zero] at bound
    exact not_lt_of_le bound positive
  have one : le (num 1) (peak d) := by
    rw [equal,numeral 0]
    exact Wire.succMono (zero_le i)
  have initial : le (tower (num 4 : M)) (rateAt (num 1)) := by
    simp only [towerFour,rateAt,width,← num_add,← numeral,← num_pow,← num_mul]
    exact le_of_lt (num_lt.mpr (by decide : 16 < 24))
  have size := le_trans initial (rateMono one)
  have impossible := MatrixRouteBudget.readyGrowth (limit d) (peak d)
    (num 4) (rate d) (le_of_lt (num_lt.mpr (by decide : 1 < 4))) size clock
  have indices : le (add (peak d) (peak d)) (S (add (num 4) (peak d))) := by
    simpa only [numeral 4,succ_add] using add_le_add_right upper (peak d)
  exact not_lt_of_le (towerMono indices) impossible

theorem readyIff :
    Stack.Ready (limit d) (S (peak d)) (rate d) ↔ le (num 6) (peak d) :=
  ⟨readyPeak,ready⟩

variable {s t h H l b : M} {T : Table s t} {L : Series T h H l}
  {P : Slots T h M}

theorem routePeak {p : Env.Finite P b} (interval : Route L p d) :
    le (num 6) (peak d) := by
  obtain ⟨w,z,path,_,blank,_,_⟩ := interval
  exact readyPeak ⟨w.2.val,z.2.val,blank,w.2.property,z.2.property,path.2⟩

#print axioms readyPeak
#print axioms readyIff
#print axioms routePeak
end LTF.RULES.MatrixReplacementTime
