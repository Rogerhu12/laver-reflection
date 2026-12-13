import LTF.Integration.FixedTape
import LTF.B.FinalRows
import LTF.C.LevelQuery
import LTF.C.StrictTail

namespace LTF.C.Hilbert.OpenB
open Formula LTF

def topCore (x y : Fin 8) :=
  conj (read (B.ArithGraph.successor x 6))
    (conj (read (B.EmbeddingFormula.functionOn (7 : Fin 8) 6))
      (conj (read (B.ArithGraph.entry 7 x y)) (read (B.ArithGraph.univ
        (B.ArithGraph.univ (B.ArithGraph.arr
          (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9)))))))

private theorem freshSlots {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def levels := imp (conj low domainStage) (Endpoint.trans 3)
def targetLevels := imp (conj high targetStage) (Endpoint.trans 4)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def transitiveDomain : Tree levels := by
  let p := conj low domainStage
  let body := topCore 1 3
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have d : Seq [p] (Endpoint.trans 3) := by
    apply Seq.obtainEx f _ (freshSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (freshSlots (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have q : Seq Γ (EntryCanon.query 7 1 3) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact ((((Seq.mp.liftTree Endpoint.low).mp a.weak.weak).mp u.first).mp q).mp r
  exact d.intro.proof

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def transitiveTarget : Tree targetLevels := by
  let p := conj high targetStage
  let body := topCore 2 4
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (Endpoint.trans 2) := Alpha.convert h.first.first.first (by decide)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have d : Seq [p] (Endpoint.trans 4) := by
    apply Seq.obtainEx f _ (freshSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (freshSlots (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have q : Seq Γ (EntryCanon.query 7 2 4) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact ((((Seq.mp.liftTree Endpoint.high).mp a.weak.weak).mp u.first).mp q).mp r
  exact d.intro.proof

theorem domainPrf :
    B.Prf .zf (code transitiveDomain) (toB levels).code = true := checked transitiveDomain

theorem targetPrf :
    B.Prf .zf (code transitiveTarget) (toB targetLevels).code = true := checked transitiveTarget

#check domainPrf
#check targetPrf
#print axioms domainPrf
#print axioms targetPrf
end LTF.C.Hilbert.OpenB

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace LTF.C.Hilbert.OpenB
open Formula LTF

def startPremise := conj zeroIndex (conj start (conj low critical))
def basics := conj natArg (conj tailPremise startPremise)
def grows := imp CriticalMove.members Growth.conclusion
def recovered := conj (Endpoint.trans 3) (conj (Endpoint.trans 4) grows)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
def finiteChain : Tree (imp basics grows) := by
  let Γ := [CriticalMove.members,basics]
  have h : Seq Γ basics := Seq.top.weak
  have a := h.second.first
  have d := h.second.second
  have ord : Seq Γ CriticalMove.linear := Alpha.convert d.second.second.first.first.second.second
    (by decide)
  have k := d.second.second.second
  have f : Seq Γ CriticalMove.fixes := Alpha.convert k.second.second.second (by decide)
  have n : Seq Γ (neg (EntryCanon.query 5 9 9)) := Alpha.convert k.second.second.first (by decide)
  have g : Seq Γ CriticalMove.given := Seq.pair k.first (Seq.pair n (Seq.pair f ord))
  have z : Seq Γ InitialIndex.initial :=
    Seq.pair d.first (Alpha.convert d.second.first (by decide))
  have nt : Seq Γ Statement.inductiveAtZero := Alpha.convert h.first (by decide)
  have s : Seq Γ ChainTail.single := Alpha.convert a.second.first.first.second (by decide)
  have r : Seq Γ ChainTail.ranged := Alpha.convert a.second.first.second (by decide)
  have t : Seq Γ ChainTail.iteration :=
    (Seq.mp.liftTree (Alpha.sound 64 iteration ChainTail.iteration (by decide))).mp a.second.second
  have l : Seq Γ ChainTail.laws := Seq.pair a.first (Seq.pair s (Seq.pair r t))
  have p : Seq Γ Growth.inputs := Seq.pair nt (Seq.pair l (Seq.pair z (Seq.pair g Seq.top)))
  exact ((Seq.mp.liftTree Growth.derive).mp p).intro.intro.proof

theorem finiteChainPrf :
    B.Prf .zf (code finiteChain) (toB (imp basics grows)).code = true := checked finiteChain

#check finiteChainPrf
#print axioms finiteChainPrf
end LTF.C.Hilbert.OpenB

namespace LTF.C.Hilbert.Direct
open LTF Formula
open LTF.C.Statement

def prepared := OpenB.universal (imp OpenB.recovered (imp ChainTail.result segmentGoal))

private def recovered {Γ : List Formula} : Seq (OpenB.context ++ Γ) OpenB.recovered := by
  let Δ := OpenB.context ++ Γ
  have d0 : Seq Δ OpenB.critical := Seq.top
  have d1 : Seq Δ OpenB.start := Seq.top.weak
  have d2 : Seq Δ OpenB.zeroIndex := Seq.top.weak.weak
  have d3 : Seq Δ OpenB.iteration := Seq.top.weak.weak.weak
  have d4 : Seq Δ OpenB.sequenceMap := Seq.top.weak.weak.weak.weak
  have d5 : Seq Δ OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have d7 : Seq Δ OpenB.targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have d8 : Seq Δ OpenB.domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have d11 : Seq Δ OpenB.high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have d12 : Seq Δ OpenB.low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have d13 : Seq Δ OpenB.natArg := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have a := (Seq.mp.liftTree OpenB.transitiveDomain).mp (Seq.pair d12 d8)
  have b := (Seq.mp.liftTree OpenB.transitiveTarget).mp (Seq.pair d11 d7)
  have t : Seq Δ OpenB.tailPremise := Seq.pair d5 (Seq.pair d4 d3)
  have u : Seq Δ OpenB.startPremise := Seq.pair d2 (Seq.pair d1 (Seq.pair d12 d0))
  have g := (Seq.mp.liftTree OpenB.finiteChain).mp (Seq.pair d13 (Seq.pair t u))
  exact Seq.pair a (Seq.pair b g)

private theorem closedPrepared : OpenB.Bounded 0 [prepared] := by
  intro v _ p hp
  obtain rfl := List.mem_singleton.mp hp
  apply OpenB.block_fresh
  intro hv
  apply OpenB.wrap_fresh (OpenB.bound10 v hv)
  have a : (imp OpenB.recovered ChainTail.result).occurs v = false := by
    by_cases h : v < 42
    · have t : (List.range 42).all (fun j => decide (j < 10) ||
          !(imp OpenB.recovered ChainTail.result).occurs j) = true := by decide
      have d := List.all_eq_true.mp t v (List.mem_range.mpr h)
      simpa [show ¬v < 10 by omega] using d
    · have b : (imp OpenB.recovered ChainTail.result).bound ≤ 42 := by decide
      exact Formula.above _ (by omega)
  rw [occurs] at a
  rw [occurs,occurs,show segmentGoal.occurs v = false from LocalProduct.goal_free v (by omega)]
  simpa using a

private def closeBlock {Γ : List Formula} {p : Formula} (c : OpenB.Bounded 0 Γ)
    (n : Nat) (s : Seq Γ p) : Seq Γ (OpenB.block p n) := by
  induction n with
  | zero => exact s
  | succ n ih => exact Seq.gen n ih (c n (Nat.zero_le _))

def prepare : Tree (imp prepared segmentInput) := by
  let goal := imp ChainTail.result segmentGoal
  have u : Seq [prepared] (wrap OpenB.context (imp OpenB.recovered goal)) :=
    OpenB.openBlock _ 10 Seq.top
  have z := (OpenB.unroll OpenB.context u).mp recovered
  have s : Seq [prepared] (wrap OpenB.context goal) := ⟨z.proof⟩
  exact (closeBlock closedPrepared 10 s).intro.proof

def fromStages : Tree (imp prepared (imp readout exactTarget)) := by
  have h : Seq [prepared] segmentInput := (Seq.mp.liftTree prepare).mp Seq.top
  exact ((Seq.mp.liftTree newJoin).mp h).intro.proof

theorem fromStagesPrf :
    B.Prf .zf (code fromStages)
      (B.Fm.imp (toB prepared) (.imp (toB readout)
        (B.X.upper B.embedding B.sigmaHat))).code = true := by
  rw [literal]
  exact checked fromStages

def withStages (s : Checked prepared) (a : Checked readout) : B.UpperInput :=
  withTail (step (compile prepare) s) a

theorem numeric (s : Checked prepared) (a : Checked readout) :
    B.BasicPR (B.d (withStages s a)) ∧ ∀ k,
      B.Prf_TE (B.d (withStages s a) k) (B.sigmaCode k) = true ∧
      B.uses (B.generate (withStages s a) k) = [k+2] :=
  B.concrete_numeric (withStages s a)

#check prepare
#check fromStagesPrf
#check withStages
#check numeric
#print axioms prepare
#print axioms fromStagesPrf
#print axioms withStages
#print axioms numeric
end LTF.C.Hilbert.Direct

end

namespace LTF.C.Hilbert.Motion
open Formula

def grow : Tree (imp OpenB.basics (imp localTests Growth.conclusion)) := by
  have h : Seq [localTests,OpenB.basics] OpenB.basics := Seq.top.weak
  have z := (Seq.mp.liftTree OpenB.finiteChain).mp h
  exact (z.mp ((Seq.mp.liftTree members).mp Seq.top)).intro.intro.proof

theorem growPrf :
    LTF.B.Prf .zf (code grow) (toB (imp OpenB.basics (imp localTests Growth.conclusion))).code =
      true := checked grow

#check growPrf
#print axioms growPrf
end LTF.C.Hilbert.Motion

namespace LTF.C.Hilbert.Direct
open LTF Laver.Arith

/-- The same fixed proof is passed to both of B's checked PA deductions.
The inference still needs the two pure ZF tapes in its arguments. -/
theorem lastRows (s : Checked prepared) (a : Checked readout) :
    PA (B.withTarget.certified (withStages s a)) ∧
    PA (B.withLast.certified (withStages s a)) :=
  ⟨B.target_PA (withStages s a), B.finalRows_PA (withStages s a)⟩

#check lastRows
#print axioms lastRows
end LTF.C.Hilbert.Direct

section
namespace LTF.C.Hilbert.OpenB
open Formula LTF

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def domainClosure := imp (conj low domainStage) (LevelQuery.cells 3)

def domainPairs : Tree domainClosure := by
  let p := conj low domainStage
  let body := topCore 1 3
  have h : Seq [p] p := Seq.top
  have l : Seq [p] (LimitPair.limit.change 30 1) := by
    have d : Seq [p] (LimitPair.down.change 30 1) :=
      Alpha.convert h.first.first.second.first (by decide)
    have s : Seq [p] (LimitPair.linear.change 30 1) :=
      Alpha.convert h.first.first.second.second (by decide)
    have t : Seq [p] (LimitPair.step.change 30 1) :=
      Alpha.convert h.first.second.second (by decide)
    exact Seq.pair d (Seq.pair s t)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have d : Seq [p] (LevelQuery.cells 3) := by
    apply Seq.obtainEx f _ (freshSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (freshSlots (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have m : Seq Γ (LevelQuery.function 7) := Alpha.convert u.second.first.second (by decide)
    have q : Seq Γ (EntryCanon.query 7 1 3) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact (((((Seq.mp.liftTree LevelQuery.domain).mp l.weak.weak).mp u.first).mp m).mp q).mp r
  exact d.intro.proof

theorem domainPairPrf :
    B.Prf .zf (code domainPairs) (toB domainClosure).code = true := checked domainPairs

#check domainPairPrf
#print axioms domainPairPrf

def targetClosure := imp (conj high targetStage) (LevelQuery.cells 4)

def targetPairs : Tree targetClosure := by
  let p := conj high targetStage
  let body := topCore 2 4
  have h : Seq [p] p := Seq.top
  have l : Seq [p] (LimitPair.limit.change 30 2) := by
    have d : Seq [p] (LimitPair.down.change 30 2) :=
      Alpha.convert h.first.first.second.first (by decide)
    have s : Seq [p] (LimitPair.linear.change 30 2) :=
      Alpha.convert h.first.first.second.second (by decide)
    have t : Seq [p] (LimitPair.step.change 30 2) :=
      Alpha.convert h.first.second.second (by decide)
    exact Seq.pair d (Seq.pair s t)
  have f : Seq [p] (ex 6 (ex 7 body)) := h.second
  have d : Seq [p] (LevelQuery.cells 4) := by
    apply Seq.obtainEx f _ (freshSlots (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (freshSlots (by decide)) (by decide)
    let Γ := [body,ex 7 body,p]
    have u : Seq Γ body := Seq.top
    have m : Seq Γ (LevelQuery.function 7) := Alpha.convert u.second.first.second (by decide)
    have q : Seq Γ (EntryCanon.query 7 2 4) := Alpha.convert u.second.second.first (by decide)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide))).mp u.second.second.second
    exact (((((Seq.mp.liftTree LevelQuery.target).mp l.weak.weak).mp u.first).mp m).mp q).mp r
  exact d.intro.proof

theorem targetPairPrf :
    B.Prf .zf (code targetPairs) (toB targetClosure).code = true := checked targetPairs

#check targetPairPrf
#print axioms targetPairPrf

end LTF.C.Hilbert.OpenB
end

namespace LTF.C.Hilbert.Motion
open Formula

def lastTwo := imp OpenB.basics (imp localTests StrictTail.result)

def strict : Tree lastTwo := by
  let Γ := [localTests,OpenB.basics]
  have h : Seq Γ OpenB.basics := Seq.top.weak
  have g := ((Seq.mp.liftTree grow).mp h).mp Seq.top
  have a := h.second.first
  have d := (Seq.mp.liftTree OpenB.tailProof).mp a
  exact ((((Seq.mp.liftTree StrictTail.derive).mp g).mp d).mp a.first).intro.intro.proof

theorem strictPrf :
    LTF.B.Prf .zf (code strict) (toB lastTwo).code = true := checked strict

#check strictPrf
#print axioms strictPrf
end LTF.C.Hilbert.Motion
