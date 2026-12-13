import LTF.C.Envelope
import LTF.C.FixedMotion

/-! The concrete domain and target are closed under power sets and
under restriction to a member when its image is bounded by a member.
No hypothesis places the unrestricted graph in either level. -/
namespace LTF.C.Hilbert.InternalCut
open Formula OpenB RankRule LTF
open EntryCanon (query)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def conclusion (v : Nat) := conj (RankPower.exactPower.change 31 v) (Envelope.allCuts v)
def stage (i v : Nat) := conj (Endpoint.rule H)
  (conj (query H i v) (all 36 (imp (mem 36 i) (ex 37 (query H 36 37)))))
def law (i v : Nat) := imp (Endpoint.trans i) (imp (LimitPair.limit.change 30 i)
  (imp (stage i v) (conclusion v)))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def general : Tree (law 30 31) := by
  unfold law
  rw [change_same]
  let Γ := [stage 30 31,LimitPair.limit,Endpoint.trans 30]
  have s : Seq Γ (stage 30 31) := Seq.top
  have h : Seq Γ LimitPair.limit := Seq.top.weak
  have u := (Seq.mp.liftTree LimitPair.derive).mp h
  have p : Seq Γ RankPair.input :=
    Seq.pair s.first (Seq.pair s.second.first (Seq.pair s.second.second u))
  have a := (Seq.mp.liftTree RankPower.power).mp p
  have b := (Seq.mp.liftTree Envelope.universal).mp (Seq.pair p Seq.top.weak.weak)
  unfold conclusion
  rw [change_same]
  exact (Seq.pair a b).intro.intro.intro.proof

private def atDomain : Tree (law 1 3) := by
  have d : Seq [] (all 30 (all 31 (law 30 31))) :=
    ⟨Tree.generalize 30 (Tree.generalize 31 general)⟩
  exact ((d.inst 1 (by decide)).inst 3 (by decide)).proof

def domain : Tree (imp (conj low domainStage) (conclusion 3)) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have f : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have d : Seq [p] (LimitPair.down.change 30 1) :=
    Alpha.convert h.first.first.second.first (by decide)
  have s : Seq [p] (LimitPair.linear.change 30 1) :=
    Alpha.convert h.first.first.second.second (by decide)
  have t : Seq [p] (LimitPair.step.change 30 1) := Alpha.convert h.first.second.second (by decide)
  have l : Seq [p] (LimitPair.limit.change 30 1) := Seq.pair d (Seq.pair s t)
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have y : Seq [p] (conclusion 3) := by
    apply Seq.obtainEx g _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree atDomain).mp f.weak).mp l.weak).mp Seq.top
  exact y.intro.proof

def target : Tree (imp (conj high targetStage) (conclusion 4)) := by
  have d : Seq [] (all 1 (all 3 (imp (conj low domainStage) (conclusion 3)))) :=
    ⟨Tree.generalize 1 (Tree.generalize 3 domain)⟩
  exact ((d.inst 2 (by decide)).inst 4 (by decide)).proof

def facts := conj FixedMotion.facts (conj (conclusion 3) (conclusion 4))

def collect : Seq context facts := by
  have v : Seq context targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have u : Seq context domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have r : Seq context high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have l : Seq context low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have a := (Seq.mp.liftTree domain).mp (Seq.pair l u)
  have b := (Seq.mp.liftTree target).mp (Seq.pair r v)
  exact Seq.pair FixedMotion.collect (Seq.pair a b)

private def close {p : Formula} (d : Tree p) : (n : Nat) → Tree (block p n)
  | 0 => d
  | n+1 => Tree.generalize n (close d n)

def data : Tree (universal facts) := close collect.proof 10
def checkedFacts : Checked (universal facts) := compile data

theorem dataPrf : B.Prf .zf (code data) (toB (universal facts)).code = true := checked data

def finish (d : Seq (facts :: ChainTail.result :: context) Direct.segmentGoal) :
    Checked Direct.segmentInput := by
  have h : Seq (ChainTail.result :: context) Direct.segmentGoal := d.intro.mp collect.weak
  exact compile (close h.intro.proof 10)

def consume (d : Seq (facts :: ChainTail.result :: context) Direct.segmentGoal)
    (arith : Checked Direct.readout) : B.UpperInput :=
  Direct.withTail (finish d) arith

#check Envelope.closedProof
#print axioms Envelope.closedProof
#check domain
#print axioms domain
#check target
#print axioms target
#check checkedFacts
#print axioms checkedFacts
#check dataPrf
#print axioms dataPrf
#check finish
#print axioms finish
#check consume
#print axioms consume
end LTF.C.Hilbert.InternalCut
