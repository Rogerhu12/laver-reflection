import LTF.UG2.Geometric
import LTF.C.FastAlpha
import LTF.UG2.Envelope
import LTF.UG2.Common
import LTF.UG2.Pieces

/-! G18e. Choose two nested levels and assemble the four restrictions.
The levels and pieces can be selected before any map is chosen. -/
namespace LTF.UG2.Aperture
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D tests inSquare block)
open Agreement (level)
open Relation (fresh)
open Focus (sub)
open TransferImage (pairs)

set_option maxRecDepth 8192

private def rename {p q : Formula} {Γ : List Formula} (d : Seq Γ p)
    (ok : FastAlpha.agrees (max p.bound q.bound) p q) : Seq Γ q :=
  (Seq.mp.liftTree (FastAlpha.convert (max p.bound q.bound) p q ok)).mp d

def trans : Rule layered (Endpoint.trans D) := by
  have h : Seq [] (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  exact LTF.U1.cut Square.fromLayered h.proof

def included : Rule layered CommonLevel.included := by
  have h : Seq [level 121,layered] layered := Seq.top.weak
  have a := ((Seq.mp.liftTree NestedLevels.levelsInside).mp h).spec.mp Seq.top
  have t : Seq [level 121,layered] (imp (mem 121 D)
      (all 41 (imp (mem 41 121) (mem 41 D)))) :=
    ((Seq.mp.liftTree trans).mp h).inst 121 (by decide +kernel)
  have b := Seq.gen 121 (t.mp a).intro (fresh (by decide +kernel))
  exact (rename b (q := CommonLevel.included) (by decide +kernel)).intro.proof

def levels := all 81 (imp (level 81)
  (conj (mem 81 D) (conj (sub 81 D) (tests 81 pairs))))
def basics : Rule layered levels := by
  have h : Seq [level 121,layered] layered := Seq.top.weak
  have a := ((Seq.mp.liftTree NestedLevels.levelsInside).mp h).spec.mp Seq.top
  have b : Seq [level 121,layered] (imp (level 121) (sub 121 D)) :=
    ((Seq.mp.liftTree included).mp h).inst 121 (by decide +kernel)
  have d := b.mp Seq.top
  have u : Seq [level 121,layered] (imp (mem 15 121) (mem 15 D)) := d.inst 15 (by decide +kernel)
  have v : Seq [level 121,layered] (imp (mem 16 121) (mem 16 D)) := d.inst 16 (by decide +kernel)
  have f := (Seq.mp.liftTree LTF.UG2.Envelope.closure).mp h
  have s : Seq [inSquare 121,level 121,layered] (inSquare 121) := Seq.top
  have m := f.weak.spec.spec.mp (Seq.pair (u.weak.mp s.first) (v.weak.mp s.second))
  have w := Seq.gen 15 (Seq.gen 16 m.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have t := Seq.gen 121 (Seq.pair a (Seq.pair d w)).intro (fresh (by decide +kernel))
  exact (rename t (q := levels) (by decide +kernel)).intro.proof

def containment := conj (mem 60 61) (sub 60 61)
def inside := conj (mem 62 61) (conj (mem 63 61) (conj (mem 64 D) (mem 65 D)))
def selectedSets := conj Window.observations
  (conj containment (conj (Source.fits 60) inside))
def slots := [60,61,62,63,64,65]
def choice := block slots selectedSets

private def rooms := conj (inSquare 60) (conj (level 60) LTF.UG2.Envelope.bound)
private def small := all 41 (CommonLevel.small 41)

private def sizes : Rule (conj (level 60) (conj (piece 46 60 64) small)) (mem 64 D) := by
  let p := conj (level 60) (conj (piece 46 60 64) small)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (imp (pieceAt 46 60 64) (mem 64 D)) :=
    ((h.second.second.inst 46 (by decide +kernel)).inst 60 (by decide +kernel)).inst 64 (by decide +kernel)
  have w : Seq [p] (pieceAt 46 60 64) := by
    apply Seq.obtainEx h.first _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 128 (Seq.pair Seq.top h.second.first.weak)
  exact (a.mp w).intro.proof

private def otherSize : Rule (conj (level 61) (conj (piece 42 61 65) small)) (mem 65 D) := by
  have h : Seq [] (all 60 (all 46 (all 64 (imp (conj (level 60)
      (conj (piece 46 60 64) small)) (mem 64 D))))) :=
    ⟨.generalize 60 (.generalize 46 (.generalize 64 sizes))⟩
  exact (((h.inst 61 (by decide +kernel)).inst 42 (by decide +kernel)).inst 65 (by decide +kernel)).proof

private def nested : Rule (conj layered (level 60)) Window.descent := by
  have h : Seq [conj layered (level 60)] (conj layered (level 60)) := Seq.top
  have c := ((Seq.mp.liftTree NestedLevels.allNested).mp h.first).spec.mp h.second
  exact (Seq.pair h.second (Seq.pair ((Seq.mp.liftTree included).mp h.first) c)).intro.proof

private def farther : Rule (conj layered (level 61)) Window.other :=
  ((Seq.mp.liftTree (Δ := []) (.generalize 60 nested)).inst 61 (by decide +kernel)).proof

private def contain : Rule (conj layered LTF.UG2.Envelope.bound) containment := by
  let p := conj layered LTF.UG2.Envelope.bound
  have h : Seq [p] p := Seq.top
  have t := (Seq.mp.liftTree Square.layerFacts).mp h.first
  have k := h.second.second.first
  have d : Seq [p] (sub 60 61) := by
    apply Seq.obtainEx h.second.first _ (fresh (by decide +kernel)) (by decide +kernel)
    have a : Seq [layer 128 61,p] (imp (layer 128 61)
        (conj (mem 61 D) (Endpoint.trans 61))) :=
      t.weak.spec.inst 61 (by decide +kernel)
    have b : Seq [layer 128 61,p] (imp (mem 60 61)
        (all 41 (imp (mem 41 60) (mem 41 61)))) :=
      (a.mp Seq.top).second.inst 60 (by decide +kernel)
    exact Alpha.convert (b.mp k.weak) (by decide +kernel)
  exact (Seq.pair k d).intro.proof

private def within : Rule (conj layered (conj rooms Window.pieces)) selectedSets := by
  let p := conj layered (conj rooms Window.pieces)
  have h : Seq [p] p := Seq.top
  have t := h.second.first
  have a := t.second.first
  have b := t.second.second
  have m := h.second.second
  have l := (Seq.mp.liftTree nested).mp (Seq.pair h.first a)
  have r := (Seq.mp.liftTree farther).mp (Seq.pair h.first b.first)
  have c := (Seq.mp.liftTree contain).mp (Seq.pair h.first b)
  have d := (Seq.mp.liftTree NestedLevels.allPieces).mp h.first
  have e := (Seq.mp.liftTree sizes).mp (Seq.pair a (Seq.pair m.second.second.first d))
  have f := (Seq.mp.liftTree otherSize).mp (Seq.pair b.first (Seq.pair m.second.second.second d))
  have g := b.second.second
  have x : Seq [p] (imp (piece 43 60 62) (mem 62 61)) :=
    (g.second.inst 43 (by decide +kernel)).inst 62 (by decide +kernel)
  have y : Seq [p] (imp (piece 45 60 63) (mem 63 61)) :=
    (g.second.inst 45 (by decide +kernel)).inst 63 (by decide +kernel)
  have z := Seq.pair (x.mp m.first) (Seq.pair (y.mp m.second.first) (Seq.pair e f))
  exact (Seq.pair (Seq.pair t.first (Seq.pair l (Seq.pair r m)))
    (Seq.pair c (Seq.pair g.first z))).intro.proof

private def collect : Tree (block [62,63,64,65] Window.pieces) := by
  have m : Seq [] (all 41 (all 121 (ex 122 (piece 41 121 122)))) := ⟨Pieces.universal⟩
  have a : Seq [] (ex 62 (piece 43 60 62)) :=
    Alpha.convert ((m.inst 43 (by decide +kernel)).inst 60 (by decide +kernel)) (by decide +kernel)
  have b : Seq [] (ex 63 (piece 45 60 63)) :=
    Alpha.convert ((m.inst 45 (by decide +kernel)).inst 60 (by decide +kernel)) (by decide +kernel)
  have c : Seq [] (ex 64 (piece 46 60 64)) :=
    Alpha.convert ((m.inst 46 (by decide +kernel)).inst 60 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (ex 65 (piece 42 61 65)) :=
    Alpha.convert ((m.inst 42 (by decide +kernel)).inst 61 (by decide +kernel)) (by decide +kernel)
  have u : Seq [] (block [62,63,64,65] Window.pieces) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx c.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx d.weak.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 62 (Seq.witness 63 (Seq.witness 64 (Seq.witness 65
      (Seq.pair Seq.top.weak.weak.weak (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))))
  exact u.proof

private def gather : Rule (conj layered rooms) choice := by
  let p := conj layered rooms
  have h : Seq [Window.pieces,p] p := Seq.top.weak
  have w := (Seq.mp.liftTree within).mp (Seq.pair h.first (Seq.pair h.second Seq.top))
  have y : Seq [Window.pieces,p] choice := Seq.witness 60 (Seq.witness 61
    (Seq.witness 62 (Seq.witness 63 (Seq.witness 64 (Seq.witness 65 w)))))
  have z := Height.unpack [62,63,64,65] y (by decide +kernel)
  exact (z.intro.mp (Seq.mp.liftTree collect)).intro.proof

def build : Rule layered (tests D choice) := by
  let Γ := [inSquare D,layered]
  have h : Seq Γ layered := Seq.top.weak
  let lower := conj (level 60) (conj (mem 60 D) (inSquare 60))
  have u : Seq Γ (ex 60 lower) :=
    rename (((Seq.mp.liftTree Common.common).mp h).spec.spec.mp Seq.top) (by decide +kernel)
  have d : Seq Γ choice := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide +kernel)
    have k : Seq (lower::Γ) lower := Seq.top
    have f := ((Seq.mp.liftTree LTF.UG2.Envelope.build).mp h.weak).spec.mp k.first
    apply Seq.obtainEx f _ (fresh (by decide +kernel)) (by decide +kernel)
    have t : Seq (LTF.UG2.Envelope.bound::lower::Γ) rooms :=
      Seq.pair k.second.second.weak (Seq.pair k.first.weak Seq.top)
    exact (Seq.mp.liftTree gather).mp (Seq.pair h.weak.weak t)
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Aperture
