import LTF.C.MemberTest
import LTF.C.FixedCut
import LTF.C.Nested

/-! Use the actual elementary clause for the induction. In particular
there is no membership preservation hypothesis in the checked sentence.
All quantifiers below use the original names from the unary formula. -/
namespace LTF.C.Hilbert.FixedMotion
open Formula OpenB LTF
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def full := conj basics elementary
def sequence := conj Growth.conclusion StrictTail.result

def derive : Tree (imp full sequence) := by
  have h : Seq [full] full := Seq.top
  have m := (Seq.mp.liftTree MemberTest.members).mp h.second
  have g := ((Seq.mp.liftTree finiteChain).mp h.first).mp m
  have a := h.first.second.first
  have t := (Seq.mp.liftTree tailProof).mp a
  have s := (((Seq.mp.liftTree StrictTail.derive).mp g).mp t).mp a.first
  exact (Seq.pair g s).intro.proof

def facts := conj Nested.result (conj sequence (conj CriticalMove.members
  (conj (Endpoint.trans 3) (conj (Endpoint.trans 4)
  (conj (LevelQuery.cells 3) (conj (LevelQuery.cells 4)
  (conj (FixedCut.facts 1 3) (FixedCut.facts 2 4))))))))

def collect : Seq context facts := by
  have d0 : Seq context critical := Seq.top
  have d1 : Seq context start := Seq.top.weak
  have d2 : Seq context zeroIndex := Seq.top.weak.weak
  have d3 : Seq context iteration := Seq.top.weak.weak.weak
  have d4 : Seq context sequenceMap := Seq.top.weak.weak.weak.weak
  have d5 : Seq context sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have d6 : Seq context elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have d7 : Seq context targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have d8 : Seq context domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have d11 : Seq context high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have d12 : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have d13 : Seq context natArg := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have a := Seq.pair d12 d8
  have b := Seq.pair d11 d7
  have t : Seq context tailPremise := Seq.pair d5 (Seq.pair d4 d3)
  have s : Seq context startPremise := Seq.pair d2 (Seq.pair d1 (Seq.pair d12 d0))
  have e := (Seq.mp.liftTree derive).mp (Seq.pair (Seq.pair d13 (Seq.pair t s)) d6)
  have m := (Seq.mp.liftTree MemberTest.members).mp d6
  have u := Seq.pair ((Seq.mp.liftTree FixedCut.domain).mp a) ((Seq.mp.liftTree FixedCut.target).mp b)
  have v := Seq.pair ((Seq.mp.liftTree domainPairs).mp a)
    (Seq.pair ((Seq.mp.liftTree targetPairs).mp b) u)
  have w := Seq.pair ((Seq.mp.liftTree transitiveDomain).mp a)
    (Seq.pair ((Seq.mp.liftTree transitiveTarget).mp b) v)
  have z := ((Seq.mp.liftTree Nested.derive).mp d8).mp e.second
  exact Seq.pair z (Seq.pair e (Seq.pair m w))

private def close {p : Formula} (d : Tree p) : (n : Nat) → Tree (block p n)
  | 0 => d
  | n+1 => Tree.generalize n (close d n)

def data : Tree (universal facts) := close collect.proof 10
def checkedFacts : Checked (universal facts) := compile data

theorem dataPrf : B.Prf .zf (code data) (toB (universal facts)).code = true := checked data

/-- This is a deduction rule with an open continuation for the
construction of the carrier and multiplication on the traces. -/
def finish (next : Seq (facts :: ChainTail.result :: context) Direct.segmentGoal) :
    Checked Direct.segmentInput := by
  have h : Seq (ChainTail.result :: context) Direct.segmentGoal := next.intro.mp collect.weak
  exact compile (close h.intro.proof 10)

def consume (next : Seq (facts :: ChainTail.result :: context) Direct.segmentGoal)
    (arith : Checked Direct.readout) : B.UpperInput :=
  Direct.withTail (finish next) arith

#check MemberTest.members
#print axioms MemberTest.members
#check TruncatedMap.closedProof
#print axioms TruncatedMap.closedProof
#check checkedFacts
#print axioms checkedFacts
#check dataPrf
#print axioms dataPrf
#check finish
#print axioms finish
#check consume
#print axioms consume
end LTF.C.Hilbert.FixedMotion
