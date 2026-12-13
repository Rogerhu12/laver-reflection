import LTF.UG4.Comparison
import LTF.UG4.Slice

/-! Two independently witnessed rank stages. Only the upper graph
needs to be total below gamma. -/
namespace LTF.UG4.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open Prefix (fresh)
set_option maxRecDepth 8192

def small := conj (hierarchy 50) (conj (query 50 75 31)
  (all 36 (imp (mem 36 75) (ex 37 (query 50 36 37)))))
def large := conj (hierarchy 51) (conj (query 51 27 30) total)
def topLevel := conj (transitive 27) (ex 51 large)
def upper : Rule Prefix.levelPremise topLevel := by
  have h : Seq [Prefix.levelPremise] Prefix.levelPremise := Seq.top
  let t := Tree.generalize 1 (Tree.generalize 3 Nested.hierarchy)
  have a : Seq [Prefix.levelPremise] (imp ((OpenB.domainStage.change 1 27).change 3 30)
      (ex RankRule.H (((Nested.graph RankRule.H).change 1 27).change 3 30))) :=
    ((Seq.mp.liftTree t).inst 27 (by decide)).inst 30 (by decide)
  have b : Seq [Prefix.levelPremise] (ex 51 large) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp (a.mp h.second)
  have d : Seq [Prefix.levelPremise] (transitive 27) :=
    Alpha.convert h.first.first.first (by decide)
  exact (Seq.pair d b).intro.proof

def lowerRank := OpenB.read (B.EmbeddingFormula.rankStage (75 : Fin 140) 31)
def lowerGraph : Rule lowerRank (ex 50 small) := by
  have h : Seq [lowerRank] ((OpenB.domainStage.change 1 75).change 3 31) :=
    ⟨Alpha.sound 72 _ _ (by decide +kernel)⟩
  let t := Tree.generalize 1 (Tree.generalize 3 Nested.hierarchy)
  have a : Seq [lowerRank] (imp ((OpenB.domainStage.change 1 75).change 3 31)
      (ex RankRule.H (((Nested.graph RankRule.H).change 1 75).change 3 31))) :=
    ((Seq.mp.liftTree t).inst 75 (by decide)).inst 31 (by decide)
  exact ((Seq.mp.liftTree (Alpha.sound 64 _ (ex 50 small) (by decide +kernel))).mp
    (a.mp h)).intro.proof

def common := conj laws (query 51 27 30)
def inside := conj (mem 31 30) (all 44 (imp (mem 44 31) (mem 44 30)))
def ctx := [pair,common]

private def top : Seq ctx (clause 51 27 30) := by
  have h : Seq ctx common := Seq.top.weak
  have d : Seq ctx (imp (query 51 27 30) (clause 51 27 30)) :=
    (h.first.second.second.second.inst 27 (by decide)).inst 30 (by decide)
  exact d.mp h.second

private def included : Seq ctx (sub 31 52) := by
  have h : Seq ctx common := Seq.top.weak
  exact ((Seq.mp.liftTree compare).mp h.first).mp Seq.top

private def level : Seq ctx (mem 31 30) := by
  have p : Seq ctx pair := Seq.top
  have b : Seq ctx (iff (mem 31 30) (probe 51 27 31)) := top.inst 31 (by decide)
  have v : Seq ctx (atLower 51 27 31 75 52) := Seq.pair p.first (Seq.pair p.second.second included)
  have u : Seq ctx (probe 51 27 31) :=
    Alpha.convert (Seq.witness 75 (Seq.witness 52 v)) (by decide)
  exact b.second.mp u

private def test := mem 44 31 :: ctx
private def old := atLower 51 75 44 61 62
private def belowLevel : Seq test (mem 44 30) := by
  have p : Seq test pair := Seq.top.weak
  have h : Seq test common := Seq.top.weak.weak
  have a : Seq test (imp (mem 44 31) (mem 44 52)) := included.weak.inst 44 (by decide)
  have d : Seq test (imp (query 51 75 52) (clause 51 75 52)) :=
    (h.first.second.second.second.inst 75 (by decide)).inst 52 (by decide)
  have b : Seq test (iff (mem 44 52) (probe 51 75 44)) :=
    (d.mp p.second.second).inst 44 (by decide)
  have t : Seq test (imp (mem 75 27) (all 2 (imp (mem 2 75) (mem 2 27)))) :=
    h.first.first.inst 75 (by decide)
  have f : Seq test (imp (mem 61 75) (mem 61 27)) := (t.mp p.first).inst 61 (by decide)
  have x : Seq (old::test) old := Seq.top
  have y : Seq (old::test) (probe 51 27 44) :=
    Seq.witness 61 (Seq.witness 62 (Seq.pair (f.weak.mp x.first) x.second))
  have u : Seq test (iff (mem 44 30) (probe 51 27 44)) := top.weak.inst 44 (by decide)
  exact u.second.mp ((Height.unpack [61,62] y (by decide)).intro.mp (b.first.mp (a.mp Seq.top)))

def includeBoth : Rule common (imp pair inside) := by
  have g := Seq.gen 44 belowLevel.intro (fresh (by decide))
  exact (Seq.pair level g).intro.intro.proof

def read : Rule topLevel (imp (Geometry.layer 75 31) inside) := by
  let Γ := [Geometry.layer 75 31,topLevel]
  have a : Seq Γ (Geometry.layer 75 31) := Seq.top
  have b : Seq Γ topLevel := Seq.top.weak
  let Δ := small::large::Γ
  have s : Seq Δ small := Seq.top
  have l : Seq Δ large := Seq.top.weak
  have p : Seq Δ common := Seq.pair (Seq.pair b.first.weak.weak (Seq.pair l.second.second
    (Seq.pair s.first l.first))) l.second.first
  have e : Seq Δ (imp (mem 75 27) (ex 37 (query 51 75 37))) :=
    l.second.second.inst 75 (by decide)
  have z : Seq Δ (ex 52 (query 51 75 52)) :=
    Alpha.convert (e.mp a.first.weak.weak) (by decide)
  have m : Seq (query 51 75 52::Δ) pair :=
    Seq.pair a.first.weak.weak.weak (Seq.pair s.second.first.weak Seq.top)
  have v := ((Seq.mp.liftTree includeBoth).mp p).weak.mp m
  have w := Seq.obtainEx z v (fresh (by decide +kernel)) (by decide)
  have d := (Seq.mp.liftTree lowerGraph).mp a.second
  have u := Seq.obtainEx d.weak w (fresh (by decide +kernel)) (by decide)
  exact (Seq.obtainEx b.second u (fresh (by decide +kernel)) (by decide)).intro.intro.proof

def read128 : Rule topLevel (imp (Geometry.layer 128 31) inside) := by
  have t : Seq [] (imp topLevel (imp (Geometry.layer 128 31) inside)) :=
    (Seq.mp.liftTree (Tree.generalize 75 read)).inst 128 (by decide)
  exact t.proof
end LTF.UG4.Comparison
