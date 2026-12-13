import LTF.I.Interpret
import LTF.I.Origin
import LTF.I.Restart

/-! Two PA deductions comparing the column tests and the complete sentences. -/
namespace LTF.I.Tables
open LTF.A.Model
open Laver.Arith (Term Form PA ltSentence validF cellF)

theorem diff {M : Type} [Ops M] [IsPA M] {d c j : M}
    (hd : lt (num 1) d) (g : Good d c) (hj : lt j d) :
    Diff d c j ↔ ¬ Cell d c (num 1) j (num 0) :=
  diff_of_origin hd g hj (origin hd g hd)

/-- Quantifier order d, c, j. No power-of-two assumption or bound on
the code is needed, and the test works even for a zero shift. -/
def columnLaw : Form 0 :=
  let d : Term 3 := .var 2
  let c : Term 3 := .var 1
  let j : Term 3 := .var 0
  .all (.all (.all (.imp (.lt (.num 1) d) (.imp (validF d c).toForm (.imp (.lt j d)
    (.iff (Period.mismatchF d c j).toForm (.neg (cellF d c (.num 1) j (.num 0)).toForm)))))))

theorem columnPA : PA columnLaw := by
  apply completeness
  intro M ops pa
  simp only [columnLaw, sat, sat_iff, sat_validF, sat_mismatchF, sat_cellF, val]
  exact fun d c j hd hg hj => diff hd hg hj

theorem periodPA : PA (.iff ltSentence Period.cyclicSentence) :=
  period_of_diff diff

end LTF.I.Tables
