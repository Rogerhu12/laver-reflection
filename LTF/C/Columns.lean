import LTF.C.ColumnSet

/-! Produce the right column internally, for each carrier element.
The hypotheses for the segments make no mention of the set R. In
particular they need not be established again after separating R. -/
namespace LTF.C.Hilbert.Columns
open Formula
open Descent (R)
open Stage (elt column localData)
open Height (D segments)
open ColumnProof (traces law)
open HeightFibres (fibres cuts request)

def shared := conj traces (conj fibres (conj (LevelQuery.cells D) HeightFibres.total))
def pieces (y : Nat) := conj (law y) (conj SegmentQuery.rangeLaw (conj cuts request))
def family := all 115 (imp (elt 115) (ex segments (pieces 115)))
def output (y : Nat) := ex R (ex segments (conj (column y) localData))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def together : Tree (imp shared (imp (elt 115) (imp (column 115)
    (imp (pieces 115) (conj (column 115) localData))))) := by
  let Γ := [pieces 115,column 115,elt 115,shared]
  have h : Seq Γ shared := Seq.top.weak.weak.weak
  have a : Seq Γ (elt 115) := Seq.top.weak.weak
  have c : Seq Γ (column 115) := Seq.top.weak
  have p : Seq Γ (pieces 115) := Seq.top
  have w : Seq Γ ColumnProof.fixed := Seq.pair a (Seq.pair c p.first)
  have b : Seq Γ HeightFibres.laws :=
    Seq.pair h.second.first (Seq.pair p.second.second.first h.second.second.second)
  have t : Seq Γ ColumnProof.ticket :=
    Seq.pair h.first (Seq.pair h.second.second.first (Seq.pair p.second.first
      (Seq.pair (Seq.witness 115 w) (Seq.pair b p.second.second.second))))
  exact (Seq.pair c ((Seq.mp.liftTree ColumnProof.localStep).mp t)).intro.intro.intro.intro.proof

private def ctx := [elt 115,family,shared,Stage.total]
def each : Seq ctx (output 115) := by
  have p : Seq ctx family := Seq.top.weak
  have h : Seq ctx shared := Seq.top.weak.weak
  have t : Seq ctx Stage.total := Seq.top.weak.weak.weak
  have r := ((Seq.mp.liftTree ColumnSet.build).mp t).mp Seq.top
  have v := p.spec.mp Seq.top
  have u := ((Seq.mp.liftTree together).mp h).mp Seq.top
  apply Seq.obtainEx r _ (fresh (by decide +kernel)) (by decide)
  apply Seq.obtainEx v.weak _ (fresh (by decide +kernel)) (by decide)
  exact Seq.witness R (Seq.witness segments ((u.weak.weak.mp Seq.top.weak).mp Seq.top))

def build : Tree (imp Stage.total (imp shared (imp family (Stage.allColumns localData)))) := by
  have a := Seq.gen 115 each.intro (fresh (by decide +kernel))
  have v : Seq [family,shared,Stage.total] (imp (elt 41) (output 41)) :=
    a.inst 41 (by decide +kernel)
  exact (Seq.gen 41 v (fresh (by decide +kernel))).intro.intro.intro.proof

def selectGenerator : Tree (imp (Stage.allColumns localData) (imp (elt Stage.g)
    (output Stage.g))) := by
  have h : Seq [Stage.allColumns localData] (Stage.allColumns localData) := Seq.top
  exact (h.inst Stage.g (by decide +kernel)).intro.proof

end LTF.C.Hilbert.Columns
