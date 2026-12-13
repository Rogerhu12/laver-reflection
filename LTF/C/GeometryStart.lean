import LTF.C.GeometryMotion

/-! A positive diagonal at the first critical point and no such cell
below it, for the actual generator trace. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Stage (g)
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem startFresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def startData := conj (transitive 27) (conj IdentityDiagonal.inside
  (conj restricts (Height.describes 30 g 53)))
private def noCell := all 36 (imp (mem 36 30) (imp (edge 53 36 36) (neg (edge g 36 36))))
private def fixedCtx := [edge g 36 36,edge 53 36 36,mem 36 30,startData]
private def seenCell := conj (edge 53 36 39) (mem 36 39)

private def fixedCell : Rule startData noCell := by
  have h : Seq fixedCtx startData := Seq.top.weak.weak.weak
  have m : Seq fixedCtx (mem 36 30) := Seq.top.weak.weak
  have f : Seq fixedCtx (Coordinate.total 53 30) :=
    Alpha.convert h.second.second.first.first.second (by decide +kernel)
  have u : Seq fixedCtx (imp (Coordinate.total 53 30) (Coordinate.single 53 30)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 53 (by decide)).inst 30 (by decide)
  have s : Seq fixedCtx (imp (query 53 36 39) (imp (query 53 36 36) (eq 39 36))) :=
    ((u.mp f).spec.mp m).spec.inst 36 (by decide)
  have w := ((entryRule (Γ:=fixedCtx)).inst 53 (by decide)).inst 36 (by decide)
  have x : Seq fixedCtx (iff (query 53 36 39) (edge 53 36 39)) := w.inst 39 (by decide)
  have y : Seq fixedCtx (iff (query 53 36 36) (edge 53 36 36)) := w.inst 36 (by decide)
  have d := ((h.second.second.second.inst 36 (by decide)).inst 36 (by decide)).mp (Seq.pair m m)
  have v : Seq fixedCtx (ex 39 seenCell) := Alpha.convert (d.first.mp Seq.top) (by decide)
  have r := y.second.mp (Seq.top.weak : Seq fixedCtx (edge 53 36 36))
  have loop : Seq fixedCtx (mem 36 36) := by
    apply Seq.obtainEx v _ (startFresh (by decide +kernel)) (by decide)
    have b : Seq (seenCell::fixedCtx) seenCell := Seq.top
    have k := (s.weak.mp (x.second.weak.mp b.first)).mp r.weak
    exact eqMove k b.second (by decide)
  have n : Seq fixedCtx (neg (mem 36 36)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 36 (by decide)
  have a := Seq.deny loop n
  exact (Seq.gen 36 a.intro.intro (startFresh (by decide +kernel))).intro.proof

private def movingCtx := [motionAt 16,mem 16 27,startData]
private def movingCell : Seq movingCtx (edge g 16 16) := by
  have h : Seq movingCtx startData := Seq.top.weak.weak
  have k : Seq movingCtx (motionAt 16) := Seq.top
  have m : Seq movingCtx (mem 16 30) := (h.second.first.inst 16 (by decide)).mp Seq.top.weak
  have w := Seq.gen 15 h.second.second.second.spec.spec (startFresh (by decide +kernel))
  have d : Seq movingCtx (imp (conj (mem 16 30) (mem 16 30))
      (iff (edge g 16 16) (ex 18 (conj (edge 53 16 18) (mem 16 18))))) :=
    w.inst 16 (by decide)
  have t : Seq movingCtx (iff (edge 53 16 18) (edge 86 16 18)) :=
    ((h.second.second.first.second.inst 16 (by decide)).mp m).inst 18 (by decide)
  apply (d.mp (Seq.pair m m)).second.mp
  apply Seq.obtainEx k.first _ (startFresh (by decide +kernel)) (by decide)
  exact Seq.witness 18 (Seq.pair (t.second.weak.mp Seq.top.first) Seq.top.second)

private def earlierCells : Seq movingCtx (Right.earlier g 16) := by
  have h : Seq movingCtx startData := Seq.top.weak.weak
  have k : Seq movingCtx (motionAt 16) := Seq.top
  have tr : Seq movingCtx (imp (mem 17 16) (mem 17 27)) :=
    ((h.first.inst 16 (by decide)).mp Seq.top.weak).inst 17 (by decide)
  have ar : Seq movingCtx (imp (mem 17 27) (mem 17 30)) := h.second.first.inst 17 (by decide)
  have f : Seq movingCtx (imp (mem 17 30) (imp (edge 53 17 17) (neg (edge g 17 17)))) :=
    ((Seq.mp.liftTree fixedCell).mp h).inst 17 (by decide)
  have r := h.second.second.first.second.inst 17 (by decide)
  have a : Seq (mem 17 16::movingCtx) (mem 17 30) := ar.weak.mp (tr.weak.mp Seq.top)
  have b : Seq (mem 17 16::movingCtx) (iff (edge 53 17 17) (edge 86 17 17)) :=
    (r.weak.mp a).inst 17 (by decide)
  have v := (f.weak.mp a).mp (b.second.mp (k.second.spec.weak.mp Seq.top))
  exact Seq.gen 17 v.intro (startFresh (by decide +kernel))

private def initialCritical : Rule startData (imp (mem 16 27) (imp (motionAt 16)
    (Right.critical g 16))) := by
  have m : Seq movingCtx (mem 16 27) := Seq.top.weak
  exact (Seq.pair m (Seq.pair movingCell earlierCells)).intro.intro.intro.proof

private def firstRequirements := conj startData (conj firstMotion (conj Right.below prefixP))
private def startAssemble : Rule firstRequirements Right.start := by
  let Γ := [Right.entries 4 15 16,vacuous 4,firstRequirements]
  have h : Seq Γ firstRequirements := Seq.top.weak.weak
  have e : Seq Γ (Right.entries 4 15 16) := Seq.top
  have i : Seq Γ (vacuous 4) := Seq.top.weak
  have d := (h.second.first.spec.mp i).spec.mp e.second
  have b : Seq Γ (imp (edge 51 4 16) (mem 16 27)) :=
    (h.second.second.first.inst 4 (by decide)).spec
  have c := (((Seq.mp.liftTree initialCritical).mp h.first).mp (b.mp e.second)).mp d
  have q : Seq Γ (eq 15 g) := (h.second.second.second.first.spec.mp i).second.spec.mp e.first
  have n : Seq (neg (Right.critical 15 16)::Γ) (neg (Right.critical 15 16)) := Seq.top
  have r : Seq Γ (Right.critical 15 16) := Seq.raa c.weak (eqMove q.weak n (by decide))
  have a := Seq.gen 16 r.intro (startFresh (by decide +kernel))
  have v := Seq.gen 15 a (startFresh (by decide +kernel))
  exact (Seq.gen 4 v.intro (startFresh (by decide +kernel))).intro.proof

def start : Rule powers Right.start := by
  have h : Seq [powers] powers := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first
  have s : Seq [powers] seed := c.first.first.first.first.first
  have m := ((Seq.mp.liftTree strictFirst).mp s).mp h.second.first
  have r := (Seq.mp.liftTree rank).mp c
  have i := (Seq.mp.liftTree IdentityDiagonal.level).mp r
  have t : Seq [powers] (transitive 27) := Alpha.convert r.first.first.first (by decide +kernel)
  have a : Seq [powers] startData := Seq.pair t (Seq.pair i
    (Seq.pair c.first.first.first.second.second c.second.second.second.second.second.second))
  have b : Seq [powers] Right.below := ⟨below⟩
  have d := Seq.pair a (Seq.pair m (Seq.pair b h.second.second))
  exact ((Seq.mp.liftTree startAssemble).mp d).intro.proof

#check start
#print axioms start
end LTF.C.Hilbert.C2.Geometry
