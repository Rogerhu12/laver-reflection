import LTF.UG3.LiftSample
import LTF.UG3.Cofinal
import LTF.UG3.TruthOn

/-! A local graph can carry the elementary restrictions at all smaller
    limit cuts. This tests neither eligibility at gamma nor membership
    in the ambient pool. The cut at gamma will be read only after
    transport of the graph and both parameters. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Descent (edge)
open Interpolation (opened condition)
open Narrow (fresh)
set_option maxRecDepth 8192

def covers (d b g : Nat) := all 27 (imp (mem 27 d)
  (ex 2 (conj (edge g 27 2) (mem 2 b))))
def cuts (d g : Nat) := all 100 (imp (Narrow.le 100 d)
  (imp (Narrow.motion g) (Narrow.out g)))
def localTest (g : Nat) := all 106 (imp (edge g 27 106)
  (conj (all 109 (imp (edge g 27 109) (eq 109 106)))
  (ex 73 (ex 74 (conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (conj (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 73))
      (conj (OpenB.read (B.EmbeddingFormula.elementary (74 : Fin 120) 68 73))
        (agreesAt 68 g 74))))))))
def comparisons (d g : Nat) := all 27 (all 68 (imp (mem 27 d)
  (imp (Narrow.level 27 68) (imp (truthOn 68) (localTest g)))))

def certificate (d v : Fin 140) (b g a : Nat) := conj (Narrow.level d v)
  (conj (RankHeight.ordinal b)
  (conj (covers d.val b g)
  (conj (cuts d.val g)
  (conj (comparisons d.val g) (Height.describes v.val a g)))))

def low := certificate 116 117 small 119 118
def high := certificate 35 40 j K Height.B
def body (r : Nat) := conj (mem small r) (conj (mem 119 r) low)
def existsIn (r : Nat) := ex small (ex 119 (body r))
def images := conj (edge F small j) (conj (edge F 119 K) (edge F 117 V))

def domainLevel : Rule layered (Narrow.level 27 30) := by
  let p := conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  have a : Seq [layered] layered := Seq.top
  have h : Seq [layered] p := Seq.pair a.second.first.first a.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 96 p (Narrow.level 27 30) (by decide))).mp h).intro.proof

private def compareAt := all 27 (all 30 (imp (mem 27 i)
  (imp (Narrow.level 27 30) (imp (truthOn 30) Narrow.localMap))))

def specializeCut : Rule frame (imp (mem 27 i) (imp high Interpolation.transfer)) := by
  let Γ := [high,mem 27 i,frame]
  have h : Seq Γ high := Seq.top
  have l : Seq Γ frame := Seq.top.weak.weak
  have q := h.second.second
  have a := (Seq.mp.liftTree sourceTruth).mp l.second.first
  have z : Seq Γ compareAt := (Seq.mp.liftTree
    (Alpha.sound 152 (comparisons i K) compareAt (by decide +kernel))).mp q.second.second.first
  have r := (z.spec.spec.mp Seq.top.weak).mp ((Seq.mp.liftTree domainLevel).mp l.first.first)
  have u := Seq.pair q.second.first (r.mp a)
  have f : Seq Γ Interpolation.transfer := Seq.pair h.first
    (Seq.pair q.first (Seq.pair u q.second.second.second))
  exact f.intro.intro.intro.proof

def height : Rule layered (imp (body D) (mem small 27)) := by
  let Γ := [body D,layered]
  have h : Seq Γ (body D) := Seq.top
  have a : Seq Γ (imp (mem small D) (imp (RankHeight.ordinal small) (mem small 27))) :=
    ((Seq.mp.liftTree Cofinal.indexTest).mp Seq.top.weak).inst small (by decide)
  exact ((a.mp h.first).mp h.second.second.second.first).intro.intro.proof

def collect : Rule frame (imp (mem 27 i) (imp (body D)
    (imp images (imp high Interpolation.witnesses)))) := by
  let Γ := [high,images,body D,mem 27 i,frame]
  have h : Seq Γ (body D) := Seq.top.weak.weak
  have s : Seq Γ images := Seq.top.weak
  have l : Seq Γ frame := Seq.top.weak.weak.weak.weak
  have d := ((Seq.mp.liftTree height).mp l.first.first).mp h
  have m := (((Seq.mp.liftTree specializeCut).mp l).mp Seq.top.weak.weak.weak).mp Seq.top
  have w : Seq Γ Interpolation.matchData := Seq.pair (Seq.pair d s.first)
    (Seq.pair (Seq.pair h.second.first s.second.first) m)
  have k : Seq Γ Interpolation.witnesses := Seq.witness small (Seq.witness 119
    (Seq.witness j (Seq.witness V (Seq.witness K w))))
  exact k.intro.intro.intro.intro.intro.proof

end LTF.UG3.Small
