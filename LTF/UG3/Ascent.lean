import LTF.UG3.Falls
import LTF.UG3.Bridge

/-! The other half of the rank recursion on a truncated history.
Each index below a recorded index has a recorded level whose entire
power set is contained in the given level. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open RankRule (H sub)
open EntryCanon (query)
open Descent (edge I)
open Height (D)
open Projection (fresh reads within pack prepared)
open History (sliced model point position segment)
open Relative (subsets)
set_option maxRecDepth 8192

def upward (r g k y : Nat) := within r 69 (conj (reads r g k 69) (subsets r 69 y))
def row (r g j : Nat) := all 65 (imp (mem 65 r) (imp (reads r g j 65)
  (all 68 (imp (mem 68 r) (imp (mem 68 j) (upward r g 68 65))))))
def rises (r g i : Nat) := conj (row r g i)
  (all 64 (imp (mem 64 r) (imp (mem 64 i) (row r g 64))))

private def prior := conj (mem 68 64) (query H 68 69)
private def allSubsets : Rule (RankPair.rule 64 65) (imp prior (RankImage.power 69 65)) := by
  let Γ := [sub 15 69,prior,RankPair.rule 64 65]
  have h : Seq Γ (RankPair.rule 64 65) := Seq.top.weak.weak
  have p : Seq Γ prior := Seq.top.weak
  have v : Seq Γ (RankPair.earlier 64 15 68 69) := Seq.pair p.first (Seq.pair p.second Seq.top)
  have x : Seq Γ (ex 13 (RankPair.earlier 64 15 68 13)) := by
    let n := all 13 (neg (RankPair.earlier 64 15 68 13))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny v.weak (w.inst 69 (by decide))
  have y : Seq Γ (RankPair.test 64 15) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 64 15 2 13)))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny x.weak (w.inst 68 (by decide))
  exact (Seq.gen 15 (h.spec.second.mp y).intro (fresh (by decide))).intro.intro.proof

private def data := conj Square.readyRank (conj model (conj sliced
  (conj prepared (Relative.model D))))

private def inclusion : Rule data (imp (edge 66 64 65) (imp prior
    (conj (edge 66 68 69) (RankImage.power 69 65)))) := by
  let Γ := [prior,edge 66 64 65,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have p : Seq Γ prior := Seq.top
  have a : Seq Γ (imp (edge 66 64 65) (conj (point 64 65) (edge H 64 65))) :=
    (h.second.second.first.second.inst 64 (by decide)).inst 65 (by decide)
  have u := a.mp Seq.top.weak
  have e : Seq Γ (iff (query H 64 65) (edge H 64 65)) :=
    ((Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))).inst 64
      (by decide)).inst 65 (by decide)
  have v : Seq Γ (imp (query H 64 65) (RankPair.rule 64 65)) :=
    (h.first.first.first.inst 64 (by decide)).inst 65 (by decide)
  have y := ((Seq.mp.liftTree allSubsets).mp (v.mp (e.second.mp u.second))).mp p
  have s : Seq Γ (sub 69 69) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have d : Seq Γ (imp (sub 69 69) (mem 69 65)) := y.inst 69 (by decide)
  have t := h.second.first.second.second
  have l : Seq Γ (imp (mem 64 121) (all 41 (imp (mem 41 64) (mem 41 121)))) :=
    t.inst 64 (by decide)
  have r : Seq Γ (imp (mem 65 121) (all 41 (imp (mem 41 65) (mem 41 121)))) :=
    t.inst 65 (by decide)
  have m : Seq Γ (imp (mem 68 64) (mem 68 121)) := (l.mp u.first.first).inst 68 (by decide)
  have n : Seq Γ (imp (mem 69 65) (mem 69 121)) := (r.mp u.first.second).inst 69 (by decide)
  have g := ((Seq.mp.liftTree History.storeEntry).mp h.second.first).mp h.second.second.first
  have z := (g.mp (Seq.pair (m.mp p.first) (n.mp (d.mp s)))).mp p.second
  exact (Seq.pair z y).intro.intro.intro.proof

private def previous : Rule data (imp (edge 66 64 65) (imp prior (upward D 66 68 65))) := by
  let Γ := [prior,edge 66 64 65,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have z := (((Seq.mp.liftTree inclusion).mp h).mp Seq.top.weak).mp Seq.top
  have t := h.second.second.second.first
  have a : Seq Γ (imp (edge 66 68 69) (reads D 66 68 69)) :=
    (((Seq.mp.liftTree Projection.forward).mp t).inst 68 (by decide)).inst 69 (by decide)
  have b : Seq Γ (imp (reads D 66 68 69)
      (conj (mem 68 D) (conj (mem 69 D) (edge 66 68 69)))) :=
    (((Seq.mp.liftTree Projection.reverse).mp t).inst 68 (by decide)).inst 69 (by decide)
  have k := a.mp z.first
  have x := (b.mp k).second.first
  have m := h.second.second.second.second
  have v : Seq Γ (imp (Endpoint.trans D) (imp (conj (Relative.closedUnder D) (mem 69 D))
      (iff (RankImage.power 69 65) (subsets D 69 65)))) :=
    (((Seq.mp.liftTree Relative.powerTest).inst D (by decide)).inst 69 (by decide)).inst 65
      (by decide)
  have y := ((v.mp m.first).mp (Seq.pair m.second x)).first.mp z.second
  exact (pack 69 x (Seq.pair k y)).intro.intro.intro.proof

private def forRows : Rule data (all 64 (imp (mem 64 27) (row D 66 64))) := by
  let Γ := [mem 68 64,mem 68 D,reads D 66 64 65,mem 65 D,mem 64 27,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak.weak
  have t : Seq Γ (imp (mem 64 27) (all 41 (imp (mem 41 64) (mem 41 27)))) :=
    h.first.second.inst 64 (by decide)
  have x : Seq Γ (imp (mem 68 64) (mem 68 27)) :=
    (t.mp Seq.top.weak.weak.weak.weak).inst 68 (by decide)
  have g : Seq Γ (imp (mem 68 27) (ex 37 (query H 68 37))) :=
    h.first.first.second.second.first.inst 68 (by decide)
  have y : Seq Γ (ex 69 (query H 68 69)) := Alpha.convert (g.mp (x.mp Seq.top)) (by decide)
  have r := (Seq.mp.liftTree Projection.reverse).mp h.second.second.second.first
  have e := (r.spec.spec.mp Seq.top.weak.weak).second.second
  have u : Seq Γ (upward D 66 68 65) := by
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree previous).mp h.weak).mp e.weak).mp (Seq.pair Seq.top.weak Seq.top)
  have a := Seq.gen 68 u.intro.intro (fresh (by decide))
  have b := Seq.gen 65 a.intro.intro (fresh (by decide))
  exact (Seq.gen 64 b.intro (fresh (by decide))).intro.proof

private def increasing : Rule data (imp (mem 61 27) (rises D 66 61)) := by
  let Γ := [mem 61 27,data]
  have h : Seq Γ data := Seq.top.weak
  have a := (Seq.mp.liftTree forRows).mp h
  have p : Seq Γ (imp (mem 61 27) (row D 66 61)) := a.inst 61 (by decide)
  have t : Seq Γ (imp (mem 61 27) (all 41 (imp (mem 41 61) (mem 41 27)))) :=
    h.first.second.inst 61 (by decide)
  have u : Seq Γ (imp (mem 64 61) (mem 64 27)) := (t.mp Seq.top).inst 64 (by decide)
  have b : Seq Γ (all 64 (imp (mem 64 D) (imp (mem 64 61) (row D 66 64)))) :=
    Seq.gen 64 (Seq.intro (Seq.intro (a.spec.weak.weak.mp (u.weak.weak.mp Seq.top))))
      (fresh (by decide))
  exact (Seq.pair (p.mp Seq.top) b).intro.intro.proof

def strong := conj History.graph (rises D 66 61)

private def finish : Rule layered (imp Square.readyRank (imp position
    (imp segment (imp sliced strong)))) := by
  let Γ := [sliced,segment,position,Square.readyRank,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have r : Seq Γ Square.readyRank := Seq.top.weak.weak.weak
  have p : Seq Γ position := Seq.top.weak.weak
  have k : Seq Γ segment := Seq.top.weak
  have f : Seq Γ sliced := Seq.top
  have y := (((((Seq.mp.liftTree History.useSegment).mp h).mp r.first.first).mp p).mp k).mp f
  have l := ((Seq.mp.liftTree Square.layerFacts).mp h).spec.spec.mp k.first
  have d := (Seq.mp.liftTree Relative.sourceModel).mp h
  have m : Seq Γ model := Seq.pair d.first l
  have a : Seq Γ (transitive D) := Alpha.convert d.first (by decide)
  have z : Seq Γ prepared := Seq.pair a (Seq.pair y.first y.second.first)
  have b : Seq Γ data := Seq.pair r (Seq.pair m (Seq.pair f (Seq.pair z d)))
  have v := ((Seq.mp.liftTree increasing).mp b).mp p.first
  exact (Seq.pair y v).intro.intro.intro.intro.intro.proof

def construct (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp Square.readyRank (imp (mem 61 27)
      (imp (EntryCanon.query H 61 62) (ex 66 strong)))) := by
  let Γ := [EntryCanon.query H 61 62,mem 61 27,Square.readyRank,ready]
  have d : Seq Γ ready := Seq.top.weak.weak.weak
  have h : Seq Γ Square.readyRank := Seq.top.weak.weak
  have l : Seq Γ layered := d.first.first.first.first.first.first
  have v : Seq Γ position := Seq.pair Seq.top.weak Seq.top
  have r := (((Seq.mp.liftTree History.coordinates).mp l).mp h).mp v
  have e := ((Seq.mp.liftTree (History.cover unit units)).mp d).mp r
  have f := (((Seq.mp.liftTree finish).mp l).mp h).mp v
  have z : Seq Γ (ex 66 strong) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree History.separate) _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 66 ((f.weak.weak.mp Seq.top).weak.mp Seq.top)
  exact z.intro.intro.intro.intro.proof

end LTF.UG3.Ascent
