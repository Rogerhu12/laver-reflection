import LTF.C.ProductAmbient
import LTF.C.RowBox

/-! The three power bounds used to collect the rows are available
in the very source level named by the ambient witness. -/
namespace LTF.C.Hilbert.SourcePower
open Formula

private def atLimit : Tree (imp LimitPair.input RankPower.result) := by
  have h : Seq [LimitPair.input] LimitPair.input := Seq.top
  have d := (Seq.mp.liftTree LimitPair.derive).mp h.second.second.second
  have r : Seq [LimitPair.input] RankPair.input :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first d))
  exact ((Seq.mp.liftTree RankPower.derive).mp r).intro.proof

private def source := (LimitPair.input.change 30 1).change 31 3

private def specialize : Tree (imp source (RowBox.power.change 41 3)) := by
  let t := Tree.generalize 30 (Tree.generalize 31 atLimit)
  have u : Seq [] (imp source (RowBox.power.change 41 3)) :=
    ((Seq.mp.liftTree t).inst 1 (by decide)).inst 3 (by decide)
  exact u.proof

def derive : Tree (imp ProductAmbient.ord
    (imp ProductAmbient.hierarchy (imp (eq 41 3) RowBox.power))) := by
  let Γ := [eq 41 3,ProductAmbient.hierarchy,ProductAmbient.ord]
  have h : Seq Γ ProductAmbient.hierarchy := Seq.top.weak
  have o : Seq Γ ProductAmbient.ord := Seq.top.weak.weak
  have g := h.first.first
  have s : Seq Γ source := Seq.pair g.first
    (Seq.pair g.second.first (Seq.pair g.second.second o.second))
  have p := (Seq.mp.liftTree specialize).mp s
  have e : Seq Γ (eq 41 3) := Seq.top
  have n := (Seq.ax (.eqChange 41 3 (neg RowBox.power) (by decide))).mp e
  have a := ((Seq.ax (.classic (RowBox.power.change 41 3) RowBox.power)).mp n).mp p
  exact a.intro.intro.intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.SourcePower
