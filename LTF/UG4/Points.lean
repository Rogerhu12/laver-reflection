import LTF.UG4.Prefix

namespace LTF.UG4.Prefix
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (powers carrierData prefixU seed)
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 8192

def inLevel := all 34 (imp (mem 34 27) (mem 34 30))
def levelPremise := conj (OpenB.low.change 1 27) ((OpenB.domainStage.change 1 27).change 3 30)
private def readLevel : Rule levelPremise inLevel := by
  have h : Seq [conj OpenB.low OpenB.domainStage] (FixedCut.facts 1 3) := ⟨FixedCut.domain⟩
  let t := Tree.generalize 1 (Tree.generalize 3 h.first.intro.proof)
  have d : Seq [] (imp levelPremise inLevel) :=
    ((Seq.mp.liftTree t).inst 27 (by decide)).inst 30 (by decide)
  exact d.proof

def inside : Rule powers inLevel := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  have d := c.first.first.first.first.second
  have a : Seq [powers] (OpenB.low.change 1 27) := Alpha.convert d.first.first (by decide)
  have b : Seq [powers] ((OpenB.domainStage.change 1 27).change 3 30) :=
    (Seq.mp.liftTree (Alpha.sound 72 _ _ (by decide +kernel))).mp d.second.first
  exact ((Seq.mp.liftTree readLevel).mp (Seq.pair a b)).intro.proof

def restriction := all 94 (imp (mem 94 30) (all 96 (iff (edge 53 94 96) (edge 86 94 96))))
def restrictRule : Rule powers restriction := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  exact c.first.first.first.second.second.second.intro.proof

def subrange := all 24 (imp (mem 24 80) (mem 24 93))
def known := conj prefixU (conj Right.below (conj (transitive 80)
  (conj subrange (conj inLevel (conj restriction prior)))))
private def input : Rule powers known := by
  have h : Seq [powers] powers := Seq.top
  have s : Seq [powers] seed := ⟨extracted⟩
  have t : Seq [powers] (imp (nat 80) (transitive 80)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 80 (by decide)
  have tr := t.mp ((Seq.mp.liftTree nat80).mp s)
  have p := (Seq.mp.liftTree predRule).mp s
  have r := (Seq.mp.liftTree sub).mp s
  have q : Seq [powers] Right.below := ⟨LTF.UG4.below⟩
  have v : Seq [powers] inLevel := ⟨inside⟩
  have u : Seq [powers] restriction := ⟨restrictRule⟩
  exact (Seq.pair h.second.first (Seq.pair q (Seq.pair tr
    (Seq.pair r (Seq.pair v (Seq.pair u p)))))).intro.proof

private def data := [edge 51 5 26,succAt 4 5,known]
private def source := conj (query 87 4 28) (query 86 28 26)
private def step := conj (edge 51 4 28) (edge 53 28 26)
private def index : Seq data (conj (mem 4 80) (ex 28 source)) := by
  have h : Seq data known := Seq.top.weak.weak
  have s : Seq data (succAt 4 5) := Seq.top.weak
  have u : Seq data (iff (edge 51 5 26) (conj (mem 5 80) (edge 87 5 26))) :=
    (h.first.inst 5 (by decide)).inst 26 (by decide)
  have d := u.first.mp Seq.top
  have i : Seq data (iff (mem 4 5) (imp (neg (mem 4 4)) (eq 4 4))) := s.inst 4 (by decide)
  have t : Seq data (imp (mem 5 80) (all 2 (imp (mem 2 5) (mem 2 80)))) :=
    h.second.second.first.inst 5 (by decide)
  have a : Seq data (imp (mem 4 5) (mem 4 80)) := (t.mp d.first).inst 4 (by decide)
  have b := a.mp (i.second.mp (Seq.intro (Seq.ax (.refl 4))))
  have r := h.second.second.second
  have f : Seq data (imp (mem 5 80) (mem 5 93)) := r.first.inst 5 (by decide)
  have p : Seq data (imp (succAt 4 5) (imp (mem 5 93) (conj (mem 4 93)
      (all 26 (imp (query 87 5 26) (ex 27 (conj (query 87 4 27) (query 86 27 26)))))))) :=
    (r.second.second.second.inst 4 (by decide)).inst 5 (by decide)
  have z : Seq data (iff (query 87 5 26) (edge 87 5 26)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 5 (by decide)).inst 26 (by decide)
  have x := ((p.mp s).mp (f.mp d.first)).second.spec.mp (z.second.mp d.second)
  have y : Seq data (ex 28 source) := Alpha.convert x (by decide)
  exact Seq.pair b y

private def readStep : Seq (source::data) step := by
  have h : Seq data known := Seq.top.weak.weak
  have p : Seq (source::data) source := Seq.top
  have u : Seq data (iff (edge 51 4 28) (conj (mem 4 80) (edge 87 4 28))) :=
    (h.first.inst 4 (by decide)).inst 28 (by decide)
  have a : Seq data (iff (query 87 4 28) (edge 87 4 28)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 4 (by decide)).inst 28 (by decide)
  have v := u.second.weak.mp (Seq.pair index.first.weak (a.first.weak.mp p.first))
  have b : Seq data (imp (edge 51 4 28) (mem 28 27)) :=
    (h.second.first.inst 4 (by decide)).inst 28 (by decide)
  have r := h.second.second.second.second
  have c : Seq data (imp (mem 28 27) (mem 28 30)) := r.first.inst 28 (by decide)
  have f : Seq data (imp (mem 28 30) (all 96 (iff (edge 53 28 96) (edge 86 28 96)))) :=
    r.second.first.inst 28 (by decide)
  have t : Seq (source::data) (iff (edge 53 28 26) (edge 86 28 26)) :=
    (f.weak.mp (c.weak.mp (b.weak.mp v))).inst 26 (by decide)
  have g : Seq data (iff (query 86 28 26) (edge 86 28 26)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide)).inst 28 (by decide)).inst 26 (by decide)
  exact Seq.pair v (t.second.mp (g.first.weak.mp p.second))

private def out : Rule known Right.points := by
  have v : Seq data (ex 28 step) := Seq.obtainEx index.second (Seq.witness 28 readStep)
    (fresh (by decide)) (by decide)
  have d := Seq.gen 26 v.intro (fresh (by decide))
  have e := Seq.gen 4 (Seq.gen 5 d.intro (fresh (by decide))) (fresh (by decide))
  have f : Seq [known] Right.points := Alpha.convert e (by decide)
  exact f.intro.proof

def pointRule : Rule powers Right.points := cut input out
end LTF.UG4.Prefix

namespace LTF.UG4
open LTF.C.Hilbert LTF.U1 LTF.U1.Geometry

def points : Rule powers Right.points := Prefix.pointRule
end LTF.UG4
