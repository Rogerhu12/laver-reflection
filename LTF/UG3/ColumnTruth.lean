import LTF.UG3.ColumnNames

/-! Apply the independent arity calculation on each inner comparison.
    The inclusion in the target follows from the actual image entry
    and transitivity of the target. The truth sets of the small ranks
    are supplied by G06 at the original arity. -/
namespace LTF.UG3.G06
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open EntryCanon (query)
open Descent (edge)
open Small (sourceCut comparisonClause restrictionTruth)
open Narrow (fresh)
set_option maxRecDepth 16384

private def targetRank := ((conj OpenB.low OpenB.domainStage).change 1 106).change 3 107
private def upper : Rule (valid 108 106) (Endpoint.trans 107) := by
  let q := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  have h : Seq [valid 108 106] (valid 108 106) := Seq.top
  have k : Seq [valid 108 106] q := Seq.pair h.second.first h.second.second.first
  have d : Seq [valid 108 106] (imp targetRank (Endpoint.trans 107)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst
      106 (by decide)).inst 107 (by decide)
  exact (d.mp ((Seq.mp.liftTree (Alpha.sound 96 q targetRank (by decide +kernel))).mp k)).intro.proof

private def sub (a b : Nat) := all 37 (imp (mem 37 a) (mem 37 b))
private def level : Rule layered (imp sourceCut (conj (mem 68 30) (sub 68 30))) := by
  let Γ := [sourceCut,layered]
  have h : Seq Γ layered := Seq.top.weak
  have s : Seq Γ sourceCut := Seq.top
  have k : Seq Γ (imp (layer 64 68) (conj (mem 68 30) (Endpoint.trans 68))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 64 (by decide)).inst 68 (by decide)
  have v := (k.mp (Seq.pair s.first s.second.first.second)).first
  have t : Seq Γ (imp Square.rankData (Endpoint.trans 30)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst 30 (by decide)
  have x : Seq Γ (imp (mem 68 30) (all 41 (imp (mem 41 68) (mem 41 30)))) :=
    (t.mp ((Seq.mp.liftTree Square.fromLayered).mp h)).inst 68 (by decide)
  have z : Seq Γ (sub 68 30) := Alpha.convert (x.mp v) (by decide)
  exact (Seq.pair v z).intro.intro.proof

private def canonical := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
private def edgeTo : Rule (edge 108 68 73) (query 108 68 73) := by
  have a : Seq [] (iff (query 108 68 73) (edge 108 68 73)) :=
    (((Seq.mp.liftTree canonical).inst 108 (by decide)).inst 68 (by decide)).inst 73 (by decide)
  exact a.second.proof

private def subImage : Rule (valid 108 106) (imp (query 108 68 73) (sub 73 107)) := by
  let Γ := [query 108 68 73,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak
  have m : Seq Γ (all 36 (all 37 (imp (query 108 36 37) (mem 37 107)))) :=
    Alpha.convert h.second.second.second.first.first.second (by decide)
  have q : Seq Γ (imp (query 108 68 73) (mem 73 107)) :=
    (m.inst 68 (by decide)).inst 73 (by decide)
  have d : Seq Γ (imp (mem 73 107) (all 41 (imp (mem 41 73) (mem 41 107)))) :=
    ((Seq.mp.liftTree upper).mp h).inst 73 (by decide)
  have z : Seq Γ (sub 73 107) := Alpha.convert (d.mp (q.mp Seq.top)) (by decide)
  exact z.intro.intro.proof

private def agreement : Rule (Small.agreesAt 68 108 74) (agreesOn 74 108 68) := by
  let p := Small.agreesAt 68 108 74
  let Γ := [mem 37 68,p]
  have t : Seq Γ p := Seq.top.weak
  have d : Seq Γ (imp (mem 37 68) (all 105 (iff (edge 108 37 105) (edge 74 37 105)))) :=
    t.inst 37 (by decide)
  have v : Seq Γ (iff (edge 108 37 38) (edge 74 37 38)) := (d.mp Seq.top).inst 38 (by decide)
  have a : Seq Γ (iff (query 108 37 38) (edge 108 37 38)) :=
    (((Seq.mp.liftTree canonical).inst 108 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have b : Seq Γ (iff (query 74 37 38) (edge 74 37 38)) :=
    (((Seq.mp.liftTree canonical).inst 74 (by decide)).inst 37 (by decide)).inst 38 (by decide)
  have x := Seq.intro (a.second.weak.mp (v.second.weak.mp (b.first.weak.mp Seq.top)))
  have y := Seq.intro (b.second.weak.mp (v.first.weak.mp (a.first.weak.mp Seq.top)))
  have w := Seq.gen 38 (Seq.pair x y) (fresh (by decide))
  exact (Seq.gen 37 w.intro (fresh (by decide))).intro.proof

def restrictColumn (u : Inputs) : Rule layered (imp (valid 108 106) restrictionTruth) := by
  let Γ := [Small.restriction 108 68 73 74,Small.truthOn 68,Narrow.level 70 73,sourceCut,
    valid 108 106,layered]
  have a : Seq Γ (Small.restriction 108 68 73 74) := Seq.top
  have s : Seq Γ sourceCut := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak.weak
  have l : Seq Γ layered := Seq.top.weak.weak.weak.weak.weak
  have j := (Seq.mp.liftTree edgeTo).mp s.second.second.second
  have z := ((Seq.mp.liftTree subImage).mp v).mp j
  have m := ((Seq.mp.liftTree level).mp l).mp s
  have p : Seq Γ (premises 108 30 107 74 68 73) := Seq.pair m (Seq.pair z
    (Seq.pair j (Seq.pair (Seq.pair a.second.first ((Seq.mp.liftTree agreement).mp a.first)) a.second)))
  have r : Seq Γ comparisonClause :=
    ((Seq.mp.liftTree (column u)).mp v.second.second.second.first).mp p
  have e := Seq.gen 74 r.intro.intro.intro.intro (fresh (by decide +kernel))
  have f := Seq.gen 73 e (fresh (by decide +kernel))
  have g := Seq.gen 70 f (fresh (by decide +kernel))
  have t := Seq.gen 68 g (fresh (by decide +kernel))
  exact (Seq.gen 64 t (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG3.G06
