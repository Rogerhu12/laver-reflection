import LTF.UG3.LimitCodes

/-! Joint transfer to the graph image, the ordinal image and the
level image. All three parameters are actual entries of j. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Relative (entries points)
open Height (D)
open Descent (edge)
open EntryCanon (query)
open Projection (fresh applyRecord)
set_option maxRecDepth 8192

private def readRecord : Rule guarded (imp (Projection.record 3 31 32 33) (Projection.record 4 41 42 43)) := by
  have h : Seq [guarded] guarded := Seq.top
  have t : Seq [guarded] (imp (conj OpenB.elementary (conj (query 5 31 41)
      (conj (query 5 32 42) (conj (query 5 33 43) (query 5 33 43)))))
      (imp (Projection.record 3 31 32 33) (Projection.record 4 41 42 43))) :=
    ((Seq.mp.liftTree (.generalize 34 (.generalize 44 applyRecord))).inst 33
      (by decide +kernel)).inst 43 (by decide +kernel)
  exact (t.mp (Seq.pair h.first (Seq.pair h.second.first (Seq.pair h.second.second.first
    (Seq.pair h.second.second.second h.second.second.second))))).intro.proof

def tests (r g i v : Nat) := conj (Projection.record r g i v) (conj (rises r g i) (boundedLimit r i))

private def transferred (j r w : Nat) := all 31 (all 32 (all 33 (all 41 (all 42 (all 43
  (imp (entries j 31 32 33 41 42 43) (imp (tests r 31 32 33)
    (conj (conj (mem 42 w) (mem 43 w)) (tests w 41 42 43)))))))))

private def preserve : Rule OpenB.elementary (transferred 5 3 4) := by
  let Γ := [tests 3 31 32 33,entries 5 31 32 33 41 42 43,OpenB.elementary]
  have h : Seq Γ OpenB.elementary := Seq.top.weak.weak
  have p : Seq Γ (entries 5 31 32 33 41 42 43) := Seq.top.weak
  have d := (Seq.mp.liftTree Relative.locations).mp h
  have a : Seq Γ (imp (query 5 32 42) (conj (mem 32 3) (mem 42 4))) :=
    (d.inst 32 (by decide)).inst 42 (by decide)
  have b : Seq Γ (imp (query 5 33 43) (conj (mem 33 3) (mem 43 4))) :=
    (d.inst 33 (by decide)).inst 43 (by decide)
  have s : Seq Γ (tests 3 31 32 33) := Seq.top
  have v := Seq.pair h p
  have u₁ := ((Seq.mp.liftTree readRecord).mp v).mp s.first
  have u₂ := ((Seq.mp.liftTree applyRows).mp v).mp s.second.first
  have u₃ := ((Seq.mp.liftTree applyLimit).mp v).mp s.second.second
  have y := Seq.pair u₁ (Seq.pair u₂ u₃)
  have u := Seq.pair (Seq.pair (a.mp p.second.first).second (b.mp p.second.second).second) y
  have x := Seq.gen 43 u.intro.intro (fresh (by decide +kernel))
  have x := Seq.gen 42 x (fresh (by decide +kernel))
  have x := Seq.gen 41 x (fresh (by decide +kernel))
  have x := Seq.gen 33 x (fresh (by decide +kernel))
  have x := Seq.gen 32 x (fresh (by decide +kernel))
  exact (Seq.gen 31 x (fresh (by decide +kernel))).intro.proof

private def moveJ : Rule (OpenB.elementary.change 5 108) (transferred 108 3 4) := by
  have d : Seq [] (all 5 (imp OpenB.elementary (transferred 5 3 4))) :=
    ⟨.generalize 5 preserve⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def moveV : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (transferred 108 3 107) := by
  have d : Seq [] (all 4 (imp (OpenB.elementary.change 5 108)
      (transferred 108 3 4))) := ⟨.generalize 4 moveJ⟩
  exact (d.inst 107 (by decide +kernel)).proof

private def moveD : Rule MapCells.renamed (transferred 108 D 107) := by
  have d : Seq [] (all 3 (imp ((OpenB.elementary.change 5 108).change 4 107)
      (transferred 108 3 107))) := ⟨.generalize 3 moveV⟩
  exact (d.inst D (by decide +kernel)).proof

def images := conj (edge 108 61 70) (edge 108 62 73)
def moved := conj (conj (mem 70 107) (mem 73 107)) (tests 107 75 70 73)
def info := conj (points D 66 61 62) (tests D 66 61 62)
private def compareMap : Rule (valid 108 106) (imp info (imp images
    (imp (query 108 66 75) moved))) := by
  let Γ := [query 108 66 75,images,info,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak
  have p : Seq Γ info := Seq.top.weak.weak
  have e : Seq Γ images := Seq.top.weak
  have d := (Seq.mp.liftTree MapCells.lower).mp h.second.second.second.first
  have r := (Seq.mp.liftTree moveD).mp d
  have t : Seq Γ (imp (entries 108 66 61 62 75 70 73) (imp (tests D 66 61 62) moved)) :=
    (((((r.inst 66 (by decide +kernel)).inst 61 (by decide +kernel)).inst 62 (by decide +kernel)).inst 75
      (by decide +kernel)).inst 70 (by decide +kernel)).inst 73 (by decide +kernel)
  have a := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have b : Seq Γ (iff (query 108 61 70) (edge 108 61 70)) :=
    (((Seq.mp.liftTree a).inst 108 (by decide)).inst 61 (by decide)).inst 70 (by decide)
  have c : Seq Γ (iff (query 108 62 73) (edge 108 62 73)) :=
    (((Seq.mp.liftTree a).inst 108 (by decide)).inst 62 (by decide)).inst 73 (by decide)
  have u := t.mp (Seq.pair Seq.top (Seq.pair (b.second.mp e.first) (c.second.mp e.second)))
  exact (u.mp p.second).intro.intro.intro.intro.proof

private def obtainGraph : Rule (valid 108 106) (imp (mem 66 D) (ex 75 (query 108 66 75))) := by
  let Γ := [mem 66 D,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak
  have t : Seq Γ (Coordinate.total 108 D) :=
    Alpha.convert h.second.second.second.first.first.first.second (by decide)
  have a : Seq Γ (imp (mem 66 D) (ex 37 ((LevelQuery.unique 108).change 36 66))) :=
    t.inst 66 (by decide)
  have x : Seq Γ (ex 37 (query 108 66 37)) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    let q := (LevelQuery.unique 108).change 36 66
    have v : Seq (q::Γ) q := Seq.top
    exact Seq.witness 37 v.first
  have y : Seq Γ (ex 75 (query 108 66 75)) := Alpha.convert x (by decide)
  exact y.intro.intro.proof

def send : Rule layered (imp (valid 108 106) (imp strong
    (imp (limits 61) (imp images (ex 75 moved))))) := by
  let Γ := [images,limits 61,strong,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak
  have p : Seq Γ strong := Seq.top.weak.weak
  have d := (Seq.mp.liftTree Relative.sourceModel).mp h
  have t := (Seq.mp.liftTree Projection.source).mp (Seq.pair d.first p.first)
  have s : Seq Γ (imp (conj (Endpoint.trans D) (mem 61 D))
      (iff (limits 61) (boundedLimit D 61))) :=
    ((Seq.mp.liftTree absolute).inst D (by decide)).inst 61 (by decide)
  have f : Seq Γ info := Seq.pair t.first (Seq.pair t.second
    (Seq.pair p.second ((s.mp (Seq.pair d.first t.first.second.first)).first.mp Seq.top.weak)))
  have g := ((Seq.mp.liftTree obtainGraph).mp v).mp t.first.first
  have u := (((Seq.mp.liftTree compareMap).mp v).mp f).mp Seq.top
  have w : Seq Γ (ex 75 moved) := by
    apply Seq.obtainEx g _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 75 (u.weak.mp Seq.top)
  exact w.intro.intro.intro.intro.intro.proof

end LTF.UG3.Ascent
