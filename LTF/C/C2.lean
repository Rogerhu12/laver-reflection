import LTF.C.PointSequence
import LTF.C.DirectRules
import LTF.C.Reindex
import LTF.C.Witness
import LTF.C.RankCut
import LTF.C.AppliedCut

/-! A reduction at the literal Direct interface. The downstream construction
gets the cut graph and the final three points simultaneously. The remaining
object formula still requires the construction of the trace algebra and
the power graphs. -/
namespace LTF.C.Hilbert.C2
open Formula OpenB LTF DirectRules

def facts := conj AppliedCut.conclusion
  (conj RankCut.result (conj WitnessTransfer.allLengths PointSequence.facts))

def collect : Seq context facts := by
  have e : Seq context elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have h : Seq context domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have l : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have r := (Seq.mp.liftTree RankCut.derive).mp (Seq.pair l h)
  have w := (Seq.mp.liftTree WitnessTransfer.derive).mp e
  exact Seq.pair AppliedCut.collect (Seq.pair r (Seq.pair w PointSequence.collect))

def checkedFacts : Checked (universal facts) := compile (PointSequence.universalize collect.proof 10)

def matrix := (PointSequence.matrix.change 30 80).change 31 81
def answer := LocalProduct.input.change 0 80
def needed := guards (quantify PointSequence.vars (imp matrix answer))
def remaining := universal (imp ChainTail.result (imp facts needed))

private theorem clear (i : Nat) (h : i ∈ PointSequence.vars) : answer.occurs i = false := by
  have a : i ≠ 0 ∧ i ≠ 80 := by
    simp [PointSequence.vars] at h
    omega
  exact Formula.unchangedFree LocalProduct.input (x:=0) (y:=80) (LocalProduct.free _ a.1) a.2

private theorem freshTerminal (i : Nat) (h : PointSequence.terminal.occurs i = false) :
    Fresh i [PointSequence.terminal] := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h

private def specialize : Tree (imp PointSequence.terminal
    (guards (Height.block PointSequence.vars matrix))) := by
  have s : Seq [PointSequence.terminal] PointSequence.terminal := Seq.top
  have t := (s.inst 80 (by decide +kernel)).inst 81 (by decide +kernel)
  have u := Seq.gen 81 t (freshTerminal _ (by decide +kernel))
  exact (Seq.gen 80 u (freshTerminal _ (by decide +kernel))).intro.proof

def usePoints : Tree (imp needed (imp PointSequence.terminal Direct.segmentGoal)) := by
  let Γ := [PointSequence.terminal,needed]
  have t : Seq Γ PointSequence.terminal := Seq.top
  have n : Seq Γ needed := Seq.top.weak
  have a := (Seq.mp.liftTree specialize).mp t
  have k := applyUnderGuards (openWitnesses (p:=matrix) PointSequence.vars clear)
  have g : Seq Γ Reindex.forward := ((Seq.mp.liftTree k).mp n).mp a
  exact ((Seq.mp.liftTree Reindex.derive).mp g).intro.intro.proof

def reduce : Tree (imp remaining Direct.segmentInput) := by
  let Γ := ChainTail.result :: context
  have d : Seq Γ (imp (imp facts needed) Direct.segmentGoal) := by
    have h : Seq (imp facts needed::Γ) facts := collect.weak.weak
    have n := (Seq.top : Seq (imp facts needed::Γ) (imp facts needed)).mp h
    exact (((Seq.mp.liftTree usePoints).mp n).mp h.second.second.second.second).intro
  exact DirectRules.cut Γ 10 d

theorem reducePrf : B.Prf .zf (code reduce)
    (toB (imp remaining Direct.segmentInput)).code = true := checked reduce

def finish (d : Checked remaining) : Checked Direct.segmentInput :=
  step (compile reduce) d

def withTail (d : Checked remaining) := Direct.withTail (finish d)

#check checkedFacts
#print axioms checkedFacts
#check reducePrf
#print axioms reducePrf
#check finish
#print axioms finish
#check withTail
#print axioms withTail
end LTF.C.Hilbert.C2
