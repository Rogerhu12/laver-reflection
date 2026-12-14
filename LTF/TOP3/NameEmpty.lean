import LTF.TOP3.NameAtoms
import LTF.TOP3.NameInfinity
import LTF.TOP3.CommandEx
import LTF.H6.Literal

/-! The empty set is present at every image time. The positive
universal tests every changed assignment, including those not
available at the starting domain of the trial. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w y : World L p d} {i k j x : M}

theorem startLow (w : World L p d) : lt h s :=
  lt_of_le_of_lt w.front.start (w.front.bound (zero_le _))

theorem Load.move (a : Load w i x) (row : Row T h j)
    (m : lt (T.action j (w.col (num 0))) s) (arg : y.arg = (domain T p d).push j w.arg) :
    Load y i (push s t j x) := by
  unfold Load
  rw [arg]
  exact Env.moved (finite T p) (proper w) row m a

def constant (L : Series T h H l) (p : lt (num 0) h) (d i x : M)
    (fixed : ∀ j, lt h s → Row T h j → push s t j x = x) : Test (frame L p d) where
  holds w := Load w i x
  stable e a := Load.stable a e
  cov := by
    intro w y hit a
    change Point.Move w y at hit
    obtain ⟨j,row,col,arg⟩ := hit
    have k := y.front.bound (zero_le _)
    rw [col] at k
    have r := Load.move a row k arg
    rw [fixed _ (startLow w) row] at r
    exact r

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem emptyYes (hc : lt (quant k (opposite (holds k i))) d) (ne : i ≠ k)
    (a : Load w i (ord (num 0) (num 0))) (e : (frame L p d).Step (num 1) w y) :
    (signs L p v hd (quant k (opposite (holds k i)))).pos y := by
  let D := constant L p d i (beta (num 0)) (fun _ hs r => betaPush p hs r _)
  apply f.allYes (k := 0) (D := D) hc e a
  intro w u z step own hit
  have h := insideNeg (subLow hc)
  obtain ⟨r,b⟩ := get u (varLow hc)
  have a' : Load w i (beta (num 0)) := own
  have no := memNo g hd h b (a'.alt hit ne) (H6.History.empty r)
  rw [f.flip (subLow hc)]
  exact (signs L p v hd _).neg.stable step no

theorem emptyCode (hc : lt (existsC i (quant k (opposite (holds k i)))) d) (ne : i ≠ k) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 3)
      (existsC i (quant k (opposite (holds k i)))) := by
  apply validAt
  intro w z step
  have low := lt_of_lt_of_le p w.front.start
  obtain ⟨u,hit,b⟩ := install (y := beta (num 0)) w (exLow hc).1
    ⟨w.front.bound (zero_le _),betaDepth low⟩
  exact f.exLater (k := 1) hc step hit fun {z} e => emptyYes g hd f (exLow hc).2 ne b e

theorem empty (hc : lt (num B.ZAx.empty.form.code) d) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (num 3) (num B.ZAx.empty.form.code) := by
  have eq : (num B.ZAx.empty.form.code : M) =
      existsC (num 0) (quant (num 7) (opposite (holds (num 7) (num 0)))) :=
    H6.Literal.emptyLabelCode
  rw [eq] at hc ⊢
  intro u v' path bad
  exact emptyCode g hd f hc (fun z => (show (0 : Nat) ≠ 7 by decide) (num_inj.mp z)) path bad

#print axioms empty
end LTF.TOP3.Command.Names
