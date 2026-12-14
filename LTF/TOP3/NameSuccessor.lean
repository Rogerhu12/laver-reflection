import LTF.TOP3.NameFixed
import LTF.TOP3.CommandOr

/-! T3-R. All image assignments see the genuine von Neumann
successor relation on the two fixed numeral parameters. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}


def succTest (i j k : M) :=
  iffC (holds k j) (disj (holds k i) (equal k i))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f


private theorem succBody (hc : lt (succTest i j k) d)
    (a : Load w i (beta n)) (b : Load w j (beta (S n))) (t : Load w k x)
    (e : (frame L p d).Step (num 5) w z) :
    (signs L p v hd (succTest i j k)).pos z := by
  have m := (iffLow hc).1
  have l := (disjLow (iffLow hc).2).1
  have r := (disjLow (iffLow hc).2).2
  apply f.iffOr hc e
  by_cases o : mem x (beta (S n))
  · refine .inl ⟨memYes g hd m t b o,?_⟩
    exact ((H6.History.successor n x).mp o).imp (memYes g hd l t a) (eqYes g hd r t a)
  · exact .inr ⟨memNo g hd m t b o,
      memNo g hd l t a (fun h => o ((H6.History.successor n x).mpr (.inl h))),
      eqNo g hd r t a (fun h => o ((H6.History.successor n x).mpr (.inr h)))⟩

theorem succYes (hc : lt (quant k (succTest i j k)) d) (ik : i ≠ k) (jk : j ≠ k)
    (a : Load w i (beta n)) (b : Load w j (beta (S n)))
    (e : (frame L p d).Step (num 6) w z) :
    (signs L p v hd (quant k (succTest i j k))).pos z := by
  let D := (naturalTest L p d i n).both (naturalTest L p d j (S n))
  apply f.allYes (k := 5) (D := D) hc e ⟨a,b⟩
  intro w u z step own hit
  have a' : Load w i (beta n) := own.1
  have b' : Load w j (beta (S n)) := own.2
  obtain ⟨x,t⟩ := get u (varLow hc)
  exact succBody g hd f (subLow hc) (a'.alt hit ik) (b'.alt hit jk) t step

#print axioms succYes
end LTF.TOP3.Command.Names
