import LTF.UG3.CandidateTests

/-! Coverage of the two leading universal quantifiers in comparisons.
A possible counterexample needs d below the tested height. Once that
is known, the asserted rank stage at d forces the second parameter
into the same level as well. -/
namespace LTF.UG3.Inward.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (Same)
open TruthBound (stage)
open CodeClosure (above)
open Ranks (fresh)
set_option maxRecDepth 16384

def checksTruth := imp above (imp (mem 68 200) (sameIn 200 (Small.truthOn 68)))
private def context := conj stage (conj above (conj (mem 64 200) (mem 119 200)))
private def tail := imp (Small.truthOn 68) (Small.testOn 68 119)
private def check := imp (mem 27 64) (imp (Narrow.level 27 68) tail)

private def indexBound : Rule context (imp (mem 27 64) (mem 27 200)) := by
  have h : Seq [context] context := Seq.top
  have a := (Seq.mp.liftTree ambientAt).mp h.first
  have d : Seq [context] (imp (mem 27 64) (mem 27 200)) :=
    (Ranks.room a.first).down h.second.second.first
  exact d.intro.proof

private def rankBound : Rule context (imp (mem 27 64) (imp (Narrow.level 27 68)
    (mem 68 200))) := by
  let Γ := [mem 27 64,context]
  have h : Seq Γ context := Seq.top.weak
  have x := ((Seq.mp.liftTree indexBound).mp h).mp Seq.top
  exact (((Seq.mp.liftTree sourceValue).mp h.first).mp x).intro.intro.proof

private def firstCover : Rule context (Relativize.cover 200 27 (all 68 check)) := by
  let p := Relativize.inside 200 27 (all 68 check)
  let Γ := [mem 27 64,p,context]
  have h : Seq Γ context := Seq.top.weak.weak
  have a : Seq Γ p := Seq.top.weak
  have x := ((Seq.mp.liftTree indexBound).mp h).mp Seq.top
  have t := (a.spec.mp x).spec.mp Seq.top
  have v := Seq.gen 68 t.intro (fresh (by decide +kernel))
  exact (Seq.gen 27 v (fresh (by decide +kernel))).intro.intro.proof

private def secondCover : Rule context (Relativize.cover 200 68 check) := by
  let p := Relativize.inside 200 68 check
  let Γ := [Narrow.level 27 68,mem 27 64,p,context]
  have h : Seq Γ context := Seq.top.weak.weak.weak
  have a : Seq Γ p := Seq.top.weak.weak
  have x := (((Seq.mp.liftTree rankBound).mp h).mp Seq.top.weak).mp Seq.top
  have t := ((a.spec.mp x).mp Seq.top.weak).mp Seq.top
  exact (Seq.gen 68 t.intro.intro (fresh (by decide +kernel))).intro.intro.proof

private def localLevel (u : RankInputs) : Rule stage (imp (mem 27 200)
    (imp (mem 68 200) (sameIn 200 (Narrow.level 27 68)))) := by
  have t := Seq.mp.liftTree (Δ:=[]) (.generalize 64 (levelTest u))
  exact (t.inst 27 (by decide +kernel)).proof

private def localTest (u : RankInputs) (inside : Rule stage graphBound)
    (test : Rule stage recognizes) (truth : Rule stage checksTruth) :
    Same [mem 68 200,mem 27 200,context] 200 check := by
  let Γ := [mem 68 200,mem 27 200,context]
  have h : Seq Γ context := Seq.top.weak.weak
  have d : Seq Γ (mem 27 200) := Seq.top.weak
  have v : Seq Γ (mem 68 200) := Seq.top
  have p : Seq Γ premise := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair v h.second.second.second))
  have x := ((Seq.mp.liftTree (testOn u inside test)).mp p).mp d
  have t := (((Seq.mp.liftTree truth).mp h.first).mp h.second.first).mp v
  have b := (((Seq.mp.liftTree (localLevel u)).mp h.first).mp d).mp v
  have y : Same Γ 200 tail := Relativize.implication t x.weak
  exact Relativize.implication (Relativize.member 200 27 64)
    (Relativize.implication b.weak y.weak.weak)

private def full (u : RankInputs) (inside : Rule stage graphBound)
    (test : Rule stage recognizes) (truth : Rule stage checksTruth) :
    Rule context (sameIn 200 (Small.comparisons 64 119)) := by
  have a : Seq [context] (Relativize.cover 200 27 (all 68 check)) := ⟨firstCover⟩
  have b : Seq [context] (Relativize.cover 200 68 check) := ⟨secondCover⟩
  have d := Relativize.universal (localTest u inside test truth) b.weak (fresh (by decide +kernel))
  exact (Relativize.universal d a (fresh (by decide +kernel))).intro.proof

def checked (u : RankInputs) (inside : Rule stage graphBound)
    (test : Rule stage recognizes) (truth : Rule stage checksTruth) :
    Rule stage (imp above (imp (mem 64 200) (imp (mem 119 200)
      (sameIn 200 (Small.comparisons 64 119))))) := by
  let Γ := [mem 119 200,mem 64 200,above,stage]
  have h : Seq Γ context := Seq.pair Seq.top.weak.weak.weak
    (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))
  exact ((Seq.mp.liftTree (full u inside test truth)).mp h).intro.intro.intro.intro.proof

end LTF.UG3.Inward.Comparison
