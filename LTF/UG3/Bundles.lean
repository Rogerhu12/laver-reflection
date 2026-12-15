import LTF.UG3.BundleRead

/-! Return the normalized statements to the exact syntax of the two
large subformulas of Small.comparisons. The ambient point is 200,
and its ordinal height is 201. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open TruthBound (stage)
open CodeClosure (above)
open AtomicClause (maps)
open Bundled (base here data truth element)
open Relativize (rel)
set_option maxRecDepth 32768

private def elem := OpenB.read (B.EmbeddingFormula.elementary (74 : Fin 120) 68 73)
private def graph := OpenB.read (B.EmbeddingFormula.mapsTo (74 : Fin 120) 68 73)
private def truthWitness := truth.change 3 68
private def localElement := ((element.change 3 68).change 4 73).change 5 74

private theorem readGraphProof : Alpha.check 100 graph (maps 74 68 73) = true := by decide +kernel
private def readGraph : Rule graph (maps 74 68 73) := Alpha.sound 100 _ _ readGraphProof
def inside74 : Rule stage (imp (mem 68 200) (imp (mem 73 200) (imp elem (mem 74 200)))) := by
  let Γ := [elem,mem 73 200,mem 68 200,stage]
  have h : Seq Γ elem := Seq.top
  have k : Seq Γ (imp stage (imp (twoPoints 200 68 73)
      (all 10 (imp (maps 10 68 73) (mem 10 200))))) :=
    ((Seq.mp.liftTree (.generalize 6 (.generalize 3 TruthBound.maps))).inst 68
      (by decide)).inst 73 (by decide)
  have a : Seq Γ (imp (maps 74 68 73) (mem 74 200)) :=
    ((k.mp Seq.top.weak.weak.weak).mp (Seq.pair Seq.top.weak.weak Seq.top.weak)).inst 74 (by decide)
  exact (a.mp ((Seq.mp.liftTree readGraph).mp h.first)).intro.intro.intro.intro.proof

private def recover {a b : Formula} (f : Rule a b) (g : Rule b a)
    (x : Rule (rel 200 a) (rel 200 b)) (y : Rule (rel 200 b) (rel 200 a)) :
    Rule (sameIn 200 a) (sameIn 200 b) := by
  have h : Seq [sameIn 200 a] (sameIn 200 a) := Seq.top
  have l : Seq [b,sameIn 200 a] a := (Seq.mp.liftTree g).mp Seq.top
  have r : Seq [rel 200 b,sameIn 200 a] (rel 200 a) := (Seq.mp.liftTree y).mp Seq.top
  exact (Seq.pair ((Seq.mp.liftTree x).mp (h.first.weak.mp l)).intro
    ((Seq.mp.liftTree f).mp (h.second.weak.mp r)).intro).intro.proof

private theorem t1Proof : Alpha.check 192 truthWitness (Small.truthOn 68) = true := by decide +kernel
private def t1 : Rule truthWitness (Small.truthOn 68) := Alpha.sound 192 _ _ t1Proof
private theorem t2Proof : Alpha.check 192 (Small.truthOn 68) truthWitness = true := by decide +kernel
private def t2 : Rule (Small.truthOn 68) truthWitness := Alpha.sound 192 _ _ t2Proof
private theorem t3Proof : Alpha.check 256 (rel 200 truthWitness) (rel 200 (Small.truthOn 68)) = true := by decide +kernel
private def t3 : Rule (rel 200 truthWitness) (rel 200 (Small.truthOn 68)) := Alpha.sound 256 _ _ t3Proof
private theorem t4Proof : Alpha.check 256 (rel 200 (Small.truthOn 68)) (rel 200 truthWitness) = true := by decide +kernel
private def t4 : Rule (rel 200 (Small.truthOn 68)) (rel 200 truthWitness) := Alpha.sound 256 _ _ t4Proof

def truth68 (u : RankInputs) : Rule stage (imp above (imp (mem 68 200)
    (sameIn 200 (Small.truthOn 68)))) := by
  let Γ := [mem 68 200,above,stage]
  have p := ((Seq.mp.liftTree (Δ:=Γ) Bundled.prepare).mp Seq.top.weak.weak).mp Seq.top.weak
  have k : Seq Γ (imp (conj base (mem 68 200)) (sameIn 200 truthWitness)) :=
    (Seq.mp.liftTree (.generalize 3 (Bundled.readTruth u))).inst 68 (by decide +kernel)
  have z := k.mp (Seq.pair p Seq.top)
  exact ((Seq.mp.liftTree (recover t1 t2 t3 t4)).mp z).intro.intro.intro.proof

private theorem e1Proof : Alpha.check 192 localElement elem = true := by decide +kernel
private def e1 : Rule localElement elem := Alpha.sound 192 _ _ e1Proof
private theorem e2Proof : Alpha.check 192 elem localElement = true := by decide +kernel
private def e2 : Rule elem localElement := Alpha.sound 192 _ _ e2Proof
private theorem e3Proof : Alpha.check 256 (rel 200 localElement) (rel 200 elem) = true := by decide +kernel
private def e3 : Rule (rel 200 localElement) (rel 200 elem) := Alpha.sound 256 _ _ e3Proof
private theorem e4Proof : Alpha.check 256 (rel 200 elem) (rel 200 localElement) = true := by decide +kernel
private def e4 : Rule (rel 200 elem) (rel 200 localElement) := Alpha.sound 256 _ _ e4Proof

private def changed (u : RankInputs) :
    Rule (conj base (TableTest.three 68 73 74)) (sameIn 200 localElement) := by
  have t := Seq.mp.liftTree (Δ:=[]) (.generalize 3 (.generalize 4
    (.generalize 5 (Bundled.readElement u))))
  have y := ((t.inst 68 (by decide +kernel)).inst 73 (by decide +kernel)).inst 74 (by decide +kernel)
  exact y.proof

def elem74 (u : RankInputs) : Rule stage (imp above (imp (mem 68 200) (imp (mem 73 200)
    (imp (mem 74 200) (sameIn 200 elem))))) := by
  let Γ := [mem 74 200,mem 73 200,mem 68 200,above,stage]
  have h : Seq Γ stage := Seq.top.weak.weak.weak.weak
  have p := ((Seq.mp.liftTree Bundled.prepare).mp h).mp Seq.top.weak.weak.weak
  have d : Seq Γ (TableTest.three 68 73 74) :=
    Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have z := (Seq.mp.liftTree (changed u)).mp (Seq.pair p d)
  exact ((Seq.mp.liftTree (recover e1 e2 e3 e4)).mp z).intro.intro.intro.intro.intro.proof

end LTF.UG3.Inward
