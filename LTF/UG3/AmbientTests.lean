import LTF.UG3.AmbientRanks
import LTF.UG3.Arity

/-! Scope the absoluteness calculations before instantiating their
    world. The larger comparison formula remains unchanged when the
    name of the ambient height changes. -/
namespace LTF.UG3.Small.Ambient
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D i V K)
open Interpolation (condition opened)
open Inward (RankInputs sameIn rankTests verify params)
open Narrow (fresh)
set_option maxRecDepth 8192

abbrev Checked := Rule TruthBound.stage (imp above (imp (mem 64 200)
  (imp (mem 119 200) (sameIn 200 (comparisons 64 119)))))

private def row (r : Nat) (d v : Fin 140) (g : Nat) :=
  imp (mem d.val r) (imp (mem v.val r) (imp (mem g r) (rankTests r d v g)))
private def tableAt (r : Nat) := all 64 (all 68 (all 119 (row r 64 68 119)))

private def allTests (u : RankInputs) (a : Checked) : Rule (region 200 201) (tableAt 200) := by
  let Γ := [mem 119 200,mem 68 200,mem 64 200,region 200 201]
  have m : Seq Γ (mem 64 200) := Seq.top.weak.weak
  have r : Seq Γ (region 200 201) := Seq.top.weak.weak.weak
  have d := (((Seq.mp.liftTree (Inward.levelTest u)).mp r.first).mp m).mp Seq.top.weak
  have e := ((((Seq.mp.liftTree a).mp r.first).mp r.second).mp m).mp Seq.top
  have k : Seq Γ (rankTests 200 64 68 119) := Seq.pair d (Seq.intro e.weak)
  have x := Seq.gen 119 k.intro.intro.intro (fresh (by decide))
  have y := Seq.gen 68 x (fresh (by decide))
  exact (Seq.gen 64 y (fresh (by decide))).intro.proof

private theorem fixedTable : (tableAt 200).occurs 201 = false := by decide +kernel

private def chooseHeight (u : RankInputs) (a : Checked) (j : Nat)
    (h : (region 200 201).allowed 201 j = true) :
    Rule ((region 200 201).change 201 j) (tableAt 200) := by
  have k := Arity.vacant j fixedTable
  have d := (Seq.mp.liftTree (Δ := []) (.generalize 201 (allTests u a))).inst j
    (Bool.and_eq_true_iff.mpr ⟨h,k.2⟩)
  simpa only [change,k.1] using d.proof

private def domainTable (u : RankInputs) (a : Checked) : Rule (region 30 27) (tableAt 30) := by
  have t := Tree.generalize 200 (chooseHeight u a 27 (by decide +kernel))
  have d : Seq [] (imp (region 30 27) (tableAt 30)) :=
    (Seq.mp.liftTree t).inst 30 (by decide +kernel)
  exact d.proof

private def etaTable (u : RankInputs) (a : Checked) : Rule (region 91 90) (tableAt 91) := by
  have t := Tree.generalize 200 (chooseHeight u a 90 (by decide +kernel))
  have d : Seq [] (imp (region 91 90) (tableAt 91)) :=
    (Seq.mp.liftTree t).inst 91 (by decide +kernel)
  exact d.proof

private def targetTable (u : RankInputs) (a : Checked) : Rule (region 107 1) (tableAt 107) := by
  have t := Tree.generalize 200 (chooseHeight u a 1 (by decide +kernel))
  have d : Seq [] (imp (region 107 1) (tableAt 107)) :=
    (Seq.mp.liftTree t).inst 107 (by decide +kernel)
  exact d.proof

private def domainRead : Rule (tableAt 30) (imp (params 30) (verify 30)) := by
  let Γ := [mem 119 30,params 30,tableAt 30]
  have h : Seq Γ (tableAt 30) := Seq.top.weak.weak
  have p : Seq Γ (params 30) := Seq.top.weak
  have d : Seq Γ (all 68 (all 119 (row 30 116 68 119))) := h.inst 116 (by decide +kernel)
  have e : Seq Γ (all 119 (row 30 116 117 119)) := d.inst 117 (by decide +kernel)
  have y := ((e.spec.mp p.second.first).mp p.second.second.first).mp Seq.top
  exact (Seq.gen 119 y.intro (fresh (by decide +kernel))).intro.intro.proof

private def etaRead : Rule (tableAt 91) (imp (params 91) (verify 91)) := by
  let Γ := [mem 119 91,params 91,tableAt 91]
  have h : Seq Γ (tableAt 91) := Seq.top.weak.weak
  have p : Seq Γ (params 91) := Seq.top.weak
  have d : Seq Γ (all 68 (all 119 (row 91 116 68 119))) := h.inst 116 (by decide +kernel)
  have e : Seq Γ (all 119 (row 91 116 117 119)) := d.inst 117 (by decide +kernel)
  have y := ((e.spec.mp p.second.first).mp p.second.second.first).mp Seq.top
  exact (Seq.gen 119 y.intro (fresh (by decide +kernel))).intro.intro.proof

private def targetRead : Rule (tableAt 107) targetTest := by
  let Γ := [tableAt 107]
  have h : Seq Γ (tableAt 107) := Seq.top
  have a : Seq Γ (all 68 (all 119 (row 107 35 68 119))) := h.inst i (by decide +kernel)
  have b : Seq Γ (all 119 (row 107 35 40 119)) := a.inst V (by decide +kernel)
  have d : Seq Γ (row 107 35 40 K) := b.inst K (by decide +kernel)
  have x := Seq.gen K d (fresh (by decide +kernel))
  have y := Seq.gen V x (fresh (by decide +kernel))
  exact (Seq.gen i y (fresh (by decide +kernel))).intro.proof

def assemble (u : RankInputs) (a : Checked) : Rule opened (imp condition absoluteness) := by
  let Γ := [condition,opened]
  have c : Seq Γ condition := Seq.top
  have o : Seq Γ opened := Seq.top.weak
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have p := ((Seq.mp.liftTree Inward.bothRanks).mp l).mp c
  have b := (Seq.mp.liftTree lower).mp l
  have d := (Seq.mp.liftTree larger).mp l
  have t := ((Seq.mp.liftTree upper).mp o).mp c
  have x := ((Seq.mp.liftTree (LTF.U1.cut (domainTable u a) domainRead)).mp b).mp p.first
  have y := ((Seq.mp.liftTree (LTF.U1.cut (etaTable u a) etaRead)).mp d).mp p.second
  have z := (Seq.mp.liftTree (LTF.U1.cut (targetTable u a) targetRead)).mp t
  exact (Seq.pair y (Seq.pair x z)).intro.intro.proof

end LTF.UG3.Small.Ambient
