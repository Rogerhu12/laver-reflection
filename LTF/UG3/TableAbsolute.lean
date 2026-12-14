import LTF.UG3.TableRules

/-! Absoluteness of the verifier's two actual Tarski tests.
All assignments on n, including those used in the universal clause,
lie in the stage by the uniform bound on graphs. -/
namespace LTF.UG3.TableTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (RankInputs sameIn)
open TruthBound (stage objects)
open Three (fresh)
set_option maxRecDepth 16384

def normal := conj (TruthBound.typed 3 8) (all 10 (imp (AtomicClause.maps 10 6 3) clauses))

private def normalAbs : Rule (conj fixed labels) (sameIn 200 normal) := by
  let Γ := [conj fixed labels]
  have h : Seq Γ (conj fixed labels) := Seq.top
  have v := h.first.first.second.second.second
  have k : Seq Γ (imp (atR 10) (imp (atR 6) (sameIn 200 (AtomicClause.maps 10 6 3)))) :=
    ((v.first.inst 10 (by decide)).inst 6 (by decide)).inst 3 (by decide)
  have m : Seq (atR 10::Γ) (atR 10) := Seq.top
  have a := (k.weak.mp m).mp h.first.second.first.first.weak
  have s := (Seq.mp.liftTree prepare).mp (Seq.pair (Seq.pair h.first.weak m) h.second.weak)
  have d := (Seq.mp.liftTree allClauses).mp s
  have c := Relativize.underAll a d.weak v.second.spec (fresh (by decide +kernel))
  have t := (Seq.mp.liftTree wellFormed).mp h.first
  exact (both t c).intro.proof

open Relativize (rel)
private def replaceFormula {a b : Formula} (f : Rule a b) (g : Rule b a)
    (x : Rule (rel 200 a) (rel 200 b)) (y : Rule (rel 200 b) (rel 200 a)) :
    Rule (sameIn 200 a) (sameIn 200 b) := by
  have h : Seq [sameIn 200 a] (sameIn 200 a) := Seq.top
  have l : Seq [b,sameIn 200 a] a := (Seq.mp.liftTree g).mp Seq.top
  have r : Seq [rel 200 b,sameIn 200 a] (rel 200 a) := (Seq.mp.liftTree y).mp Seq.top
  exact (Seq.pair ((Seq.mp.liftTree x).mp (h.first.weak.mp l)).intro
    ((Seq.mp.liftTree f).mp (h.second.weak.mp r)).intro).intro.proof

private theorem directProof : Alpha.check 112 normal AtomicClause.sat₀ = true := by decide +kernel
private def direct : Rule normal AtomicClause.sat₀ := Alpha.sound 112 _ _ directProof
private theorem reverseDirectProof : Alpha.check 112 AtomicClause.sat₀ normal = true := by decide +kernel
private def reverseDirect : Rule AtomicClause.sat₀ normal := Alpha.sound 112 _ _ reverseDirectProof
private theorem boundedProof : Alpha.check 216 (rel 200 normal) (rel 200 AtomicClause.sat₀) = true := by decide +kernel
private def bounded : Rule (rel 200 normal) (rel 200 AtomicClause.sat₀) := Alpha.sound 216 _ _ boundedProof
private theorem reverseBoundedProof : Alpha.check 216 (rel 200 AtomicClause.sat₀) (rel 200 normal) = true := by decide +kernel
private def reverseBounded : Rule (rel 200 AtomicClause.sat₀) (rel 200 normal) := Alpha.sound 216 _ _ reverseBoundedProof

private def recover : Rule (sameIn 200 normal) (sameIn 200 AtomicClause.sat₀) :=
  replaceFormula direct reverseDirect bounded reverseBounded

def sat (u : RankInputs) : Rule stage (imp Natural.hypotheses (imp (objects 3)
    (imp (mem 8 200) (sameIn 200 AtomicClause.sat₀)))) := by
  let Γ := [mem 8 200,objects 3,Natural.hypotheses,stage]
  have e : Seq Γ stage := Seq.top.weak.weak.weak
  have i : Seq Γ Natural.hypotheses := Seq.top.weak.weak
  have j : Seq Γ (objects 3) := Seq.top.weak
  have b := (((Seq.mp.liftTree (establish u)).mp e).mp j).mp (Seq.top : Seq Γ (atR 8))
  have a := ((Seq.mp.liftTree (obtainLabels u)).mp e).mp i
  have k := (Seq.mp.liftTree normalAbs).mp (Seq.pair b a)
  exact ((Seq.mp.liftTree recover).mp k).intro.intro.intro.intro.proof

def sat' (u : RankInputs) : Rule stage (imp Natural.hypotheses (imp (objects 4)
    (imp (mem 9 200) (sameIn 200 AtomicClause.sat₁)))) := by
  have h := Seq.mp.liftTree (Δ:=[]) (.generalize 3 (.generalize 8 (sat u)))
  exact ((h.inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).proof

end LTF.UG3.TableTest
