import LTF.UG2.LowEscape
import LTF.UG2.LowMembers

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/Short.lean. -/
/-! A graph which agrees on V_d inherits every escape test up to d.
Its values on the ordinals below d are bounded by the actual value at
d of the original map. No value of the restricted graph at d is used. -/
namespace LTF.UG2.LowProof
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open RankRule (H)
open Descent (edge)
open Height (D K i small)
open EntryCanon (query)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt cuts covers)

private def atStage : Rule (conj (Endpoint.trans 1) OpenB.domainStage)
    (all 34 (imp (mem 34 1) (mem 34 3))) := by
  let p := conj (Endpoint.trans 1) OpenB.domainStage
  have h : Seq [p] p := Seq.top
  have z := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have u : Seq [p] (all 34 (imp (mem 34 1) (mem 34 3))) := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    let Γ := [Nested.graph H,p]
    have b : Seq Γ (Nested.graph H) := Seq.top
    have d : Seq Γ (imp ((OrdinalIndex.input.change 30 1).change 31 3)
        (all 34 (imp (mem 34 1) (mem 34 3)))) :=
      ((Seq.mp.liftTree (.generalize 30 (.generalize 31 OrdinalIndex.derive))).inst 1
        (by decide)).inst 3 (by decide)
    exact d.mp (Seq.pair h.first.weak (Seq.pair b.second.second (Seq.pair b.first b.second.first)))
  exact u.intro.proof

def onLevel : Rule Square.rankData (all 34 (imp (mem 34 27) (mem 34 D))) := by
  have h : Seq [Square.rankData] Square.rankData := Seq.top
  have t : Seq [Square.rankData] (Endpoint.trans 27) :=
    Alpha.convert h.first.first.first (by decide)
  have q : Seq [Square.rankData] (imp (conj (Endpoint.trans 27)
      ((OpenB.domainStage.change 1 27).change 3 D)) (all 34 (imp (mem 34 27) (mem 34 D)))) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 atStage))).inst 27
      (by decide)).inst D (by decide)
  exact (q.mp (Seq.pair t h.second)).intro.proof

def below : Rule layered (all 34 (imp (mem 34 27) (mem 34 D))) :=
  LTF.U1.cut Square.fromLayered onLevel

private def contained := all 34 (imp (mem 34 116) (mem 34 117))
private def levels := conj (Endpoint.trans 116)
  (conj (Endpoint.trans 27) (conj (mem 116 27) contained))

private def locate : Rule layered (imp (layer 116 117) levels) := by
  let Γ := [layer 116 117,layered]
  have h : Seq Γ layered := Seq.top.weak
  have p : Seq Γ (layer 116 117) := Seq.top
  have t : Seq Γ (Endpoint.trans 27) := Alpha.convert h.second.first.first.first.first (by decide)
  have d : Seq Γ (LimitPair.down.change 30 27) :=
    Alpha.convert h.second.first.first.first.second.first (by decide)
  have x : Seq Γ (imp (mem 116 27) (Endpoint.trans 116)) := d.inst 116 (by decide)
  have a := x.mp p.first
  let src := OpenB.read (B.EmbeddingFormula.rankStage (116 : Fin 140) 117)
  let dst := (OpenB.domainStage.change 1 116).change 3 117
  have b : Seq Γ dst := (Seq.mp.liftTree (Alpha.sound 80 src dst (by decide))).mp p.second
  have r : Seq Γ (imp (conj (Endpoint.trans 116) dst) contained) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 atStage))).inst 116 (by decide)).inst 117
      (by decide)
  have l := r.mp (Seq.pair a b)
  exact (Seq.pair a (Seq.pair t (Seq.pair p.first l))).intro.intro.proof

private def descend : Rule levels (imp (escapes 108)
    (imp (agreesAt 117 108 119) (cuts 116 119))) := by
  have t := Tree.generalize 27 (.generalize D (.generalize i (.generalize 108
    (.generalize K ThinProof.escape))))
  have a : Seq [] (imp levels (imp (escapes 108) (imp (agreesAt 117 108 119) (cuts 116 119)))) :=
    (((((Seq.mp.liftTree t).inst 116 (by decide)).inst 117 (by decide)).inst 27 (by decide)).inst 119
      (by decide)).inst 108 (by decide)
  exact a.proof

def cutTests : Rule layered (imp (valid 108 106) (imp (layer 116 117)
    (imp (agreesAt 117 108 119) (cuts 116 119)))) := by
  let Γ := [layer 116 117,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have w := ((Seq.mp.liftTree locate).mp h).mp Seq.top
  exact (((Seq.mp.liftTree descend).mp w).mp v.second.second.second.second).intro.intro.intro.proof

private def queries := all 34 (imp (mem 34 D) (ex 2 (query 108 34 2)))
private def total : Rule (Coordinate.total 108 D) queries := by
  let p := Coordinate.total 108 D
  let Γ := [mem 34 D,p]
  have h : Seq Γ p := Seq.top.weak
  have a : Seq Γ (imp (mem 34 D) (ex 37 ((LevelQuery.unique 108).change 36 34))) :=
    h.inst 34 (by decide)
  have y : Seq Γ (ex 37 (query 108 34 37)) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  have b : Seq [p] queries := Alpha.convert (Seq.gen 34 y.intro (fresh (by decide))) (by decide)
  exact b.intro.proof

private def members := CriticalMove.members.change 5 108
private def tests := conj queries members
private def projectTests : Rule (valid 108 106) tests := by
  let v := valid 108 106
  have h : Seq [v] v := Seq.top
  have t : Seq [v] (Coordinate.total 108 D) :=
    Alpha.convert h.second.second.second.first.first.first.second (by decide)
  have m := (Seq.mp.liftTree LowMap.actualMembers).mp h.second.second.second.first
  exact (Seq.pair ((Seq.mp.liftTree total).mp t) m).intro.proof

private def access := conj (mem 34 D) (conj (mem 34 117) (mem 34 116))
private def places : Rule layered (imp (layer 116 117) (all 34 (imp (mem 34 116) access))) := by
  let Γ := [mem 34 116,layer 116 117,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have l : Seq Γ (layer 116 117) := Seq.top.weak
  have w := ((Seq.mp.liftTree locate).mp h).mp l
  have a : Seq Γ (imp (mem 116 27) (all 41 (imp (mem 41 116) (mem 41 27)))) :=
    w.second.first.inst 116 (by decide)
  have r : Seq Γ (imp (mem 34 116) (mem 34 27)) := (a.mp l.first).inst 34 (by decide)
  have d := ((Seq.mp.liftTree below).mp h).spec.mp (r.mp Seq.top)
  have t := Seq.pair d (Seq.pair (w.second.second.second.spec.mp Seq.top) Seq.top)
  exact (Seq.gen 34 t.intro (fresh (by decide +kernel))).intro.intro.proof

private def image := conj (edge 119 34 2) (mem 2 small)
private def bounded : Rule tests (imp (agreesAt 117 108 119) (imp (edge 108 116 small)
    (imp access (ex 2 image)))) := by
  let Γ := [access,edge 108 116 small,agreesAt 117 108 119,tests]
  have h : Seq Γ tests := Seq.top.weak.weak.weak
  have p : Seq Γ (agreesAt 117 108 119) := Seq.top.weak.weak
  have d : Seq Γ access := Seq.top
  have r : Seq Γ (imp (mem 34 117) (all 105 (iff (edge 108 34 105) (edge 119 34 105)))) :=
    p.inst 34 (by decide)
  have x : Seq Γ (iff (edge 108 34 2) (edge 119 34 2)) := (r.mp d.second.first).inst 2 (by decide)
  have v := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have a : Seq Γ (iff (query 108 34 2) (edge 108 34 2)) :=
    (((Seq.mp.liftTree v).inst 108 (by decide)).inst 34 (by decide)).inst 2 (by decide)
  have b : Seq Γ (iff (query 108 116 small) (edge 108 116 small)) :=
    (((Seq.mp.liftTree v).inst 108 (by decide)).inst 116 (by decide)).inst small (by decide)
  have m : Seq Γ (imp (conj (query 108 34 2) (query 108 116 small))
      (iff (mem 34 116) (mem 2 small))) :=
    (((h.second.inst 34 (by decide)).inst 116 (by decide)).inst 2 (by decide)).inst small
      (by decide)
  have y : Seq Γ (ex 2 image) := by
    apply Seq.obtainEx (h.first.spec.mp d.first) _ (fresh (by decide)) (by decide)
    have u := m.weak.mp (Seq.pair Seq.top (b.second.mp Seq.top.weak).weak)
    have e := x.first.weak.mp (a.first.weak.mp Seq.top)
    exact Seq.witness 2 (Seq.pair e (u.first.mp d.second.second.weak))
  exact y.intro.intro.intro.intro.proof

def coverTests : Rule layered (imp (valid 108 106) (imp (layer 116 117)
    (imp (agreesAt 117 108 119) (imp (edge 108 116 small) (covers 116 small 119))))) := by
  let Γ := [edge 108 116 small,agreesAt 117 108 119,layer 116 117,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak
  have a := ((Seq.mp.liftTree places).mp h).mp Seq.top.weak.weak
  have b := (Seq.mp.liftTree projectTests).mp v
  have c := (((Seq.mp.liftTree bounded).mp b).mp Seq.top.weak).mp Seq.top
  have r : Seq Γ (all 34 (imp (mem 34 116) (ex 2 image))) :=
    Seq.gen 34 (Seq.intro (c.weak.mp (a.spec.weak.mp Seq.top))) (fresh (by decide +kernel))
  have y : Seq Γ (covers 116 small 119) := Alpha.convert r (by decide)
  exact y.intro.intro.intro.intro.intro.proof

end LTF.UG2.LowProof
