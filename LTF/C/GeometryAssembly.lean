import LTF.C.LimitIndex
import LTF.C.FirstDiagonal
import LTF.C.OverlapImages
import LTF.C.TableClosure
import LTF.C.Absorption
import LTF.C.GeometryEscape
import LTF.C.IterationBuild
import LTF.C.CarrierEnds
import LTF.C.GeometryTable
import LTF.C.GeometryCarrier
import LTF.C.GeometryCuts
import LTF.C.GeometryStart
import LTF.C.GeometryLevels
import LTF.C.GeometryTyped
import LTF.C.GeometryAction
import LTF.C.GeometryPrefix
import LTF.C.GeometryOrbit
import LTF.C.MapIdentity
import LTF.C.CopySeed
import LTF.C.EligiblePool

/-! The geometry obligations still needed after the source-guard repair.
The original names, order of witnesses and direct tape consumer are
preserved. The proofs of the eliminated fields are applied below. -/
namespace LTF.C.Hilbert.C2.Geometry
open LTF Formula
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

set_option maxRecDepth 8192

structure Remaining where
  limitTests : Rule seed LimitMotion.tests
  includeLevels : Rule restricted inclusion
  restrictMap : Rule restricted elementarity
  readings : Rule ready Distribution.readings
  interpolate : Rule Before.input Before.needed
  transferCuts : Rule carrierData Overlap.laws
  diagonalTests : Rule seed FirstDiagonal.tests

section
variable {p q r : Formula}

private def compose (a : Rule p q) (b : Rule q r) : Rule p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

private def parallelRules (a : Rule p q) (b : Rule p r) : Rule p (conj q r) := by
  have h : Seq [p] p := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree a).mp h) ((Seq.mp.liftTree b).mp h)).intro.proof

private def retain (a : Rule p q) : Rule p (conj p q) :=
  parallelRules (Seq.self (Γ := []) p).proof a

private def forgetOne (v : Nat) (g : q.occurs v = false) (d : Rule p q) :
    Rule (ex v p) q :=
  (OpenB.hide (Γ := []) (p := p) (q := q) v ⟨d⟩ (by simp [Fresh]) g).intro.proof

/-- Close the continuation first. Only the *result* must be free of
the local names. In particular the premises may still use every graph. -/
private def forgetBlock (g : OpenB.UnaryGoal q) (d : Rule p q) :
    (vs : List Nat) → 0 ∉ vs → Rule (Height.block vs p) q
  | [], _ => d
  | v :: rest, h =>
    forgetOne v (g v (fun e => h (List.mem_cons.mpr (.inl e.symm))))
      (forgetBlock g d rest (fun m => h (List.mem_cons_of_mem _ m)))

private def introduceBind (p : Formula) : (n : Nat) → Rule p (Stage.bind p n)
  | 0 => (Seq.self (Γ := []) p).proof
  | n+1 => by
    have h : Seq [p] (Stage.bind p n) := ⟨introduceBind p n⟩
    exact (Seq.witness (n+1) h).intro.proof

end

def graphStep (a : Remaining) : Rule ready LocalProduct.graphs := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have ends := Seq.pair ((Seq.mp.liftTree unit).mp c) ((Seq.mp.liftTree generator).mp c)
  have m := (Seq.mp.liftTree total).mp h
  have u := (Seq.mp.liftTree (units a.readings (Before.later a.interpolate) (Before.laterAgree (Overlap.agree a.transferCuts)))).mp h
  have r := (Seq.mp.liftTree a.readings).mp h
  have b := (Seq.mp.liftTree cover).mp c
  exact (Seq.pair ends (Seq.pair m (Seq.pair u (Seq.pair r b)))).intro.proof

def orbitStep : Rule powers
    (conj Stage.links (conj Stage.leftData Right.powers)) := by
  have h : Seq [powers] powers := Seq.top
  have l := h.first
  have z := l.second.second.first
  have p := h.second.second
  have o : Seq [powers] Stage.origin := by
    have f : Rule (conj initialQ prefixP) Stage.origin := by
      have d : Seq [conj initialQ prefixP] (conj initialQ prefixP) := Seq.top
      have q := d.first.spec.weak.mp (Seq.top : Seq [vacuous 4,conj initialQ prefixP] (vacuous 4))
      have t := d.second.first.spec.weak.mp (Seq.top : Seq [vacuous 4,conj initialQ prefixP] (vacuous 4))
      have n := Seq.pair q.first (Seq.pair q.second t.second)
      exact (Seq.gen 4 n.intro (by
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        decide)).intro.proof
    exact (Seq.mp.liftTree f).mp (Seq.pair z p)
  have link : Seq [powers] Stage.links := Seq.pair l.first.second.first
    (Seq.pair ((Seq.mp.liftTree row).mp l) o)
  have b := l.second.second.second
  have graph : Seq [powers] Orbit.graphLaws := Seq.pair b.first
    (Seq.pair ((Seq.mp.liftTree bounded).mp l) (Seq.pair b.second.first
      (Seq.pair b.second.second ((Seq.mp.liftTree (realized generator)).mp l))))
  exact (Seq.pair link (Seq.pair (Seq.pair ((Seq.mp.liftTree boundTrans).mp l) graph)
    p.second.first)).intro.proof

def criticalStep (a : Remaining) : Rule system Stage.criticalData := by
  have h : Seq [system] system := Seq.top
  have p := h.first
  have c : Seq [system] carrierData := p.first.first.first.first.first.first
  have d : Rule system Diagonal.localLaws := parallelRules (action generator)
    (parallelRules restrictDiagonal (parallelRules common (FirstDiagonal.derive a.diagonalTests)))
  exact (Seq.pair ((Seq.mp.liftTree diagonalFree).mp c)
    (Seq.pair ((Seq.mp.liftTree start).mp p)
    (Seq.pair ((Seq.mp.liftTree below).mp p)
    (Seq.pair ((Seq.mp.liftTree points).mp p)
    (Seq.pair ((Seq.mp.liftTree d).mp h) ((Seq.mp.liftTree endpoints).mp p)))))).intro.proof

def setup (a : Remaining) : Rule system LocalProduct.setup := by
  have h : Seq [system] system := Seq.top
  have t : Seq [system] ticket := h.first.first.first.first
  have r := t.first
  have n : Seq [system] Statement.inductiveAtZero :=
    r.first.first.first.first.first.first.first.first.first
  have m := Seq.pair ((Seq.mp.liftTree (graphStep a)).mp r)
    ((Seq.mp.liftTree orbitStep).mp h.first)
  have l := (Seq.mp.liftTree (localStep (Before.later a.interpolate) (Before.laterAgree (Overlap.agree a.transferCuts)))).mp t
  have u := (Seq.mp.liftTree (familyStep (Before.later a.interpolate) (Before.laterAgree (Overlap.agree a.transferCuts)))).mp r
  exact (Seq.pair n (Seq.pair m (Seq.pair l
    (Seq.pair u ((Seq.mp.liftTree (criticalStep a)).mp h))))).intro.proof

private def bindStep {p q : Formula} (vs : List Nat) (hv : 0 ∉ vs)
    (d : Rule p (Height.block vs q)) (e : Rule q LocalProduct.input) :
    Rule p LocalProduct.input :=
  compose d (forgetBlock LocalProduct.free e vs hv)

def build (a : Remaining) : Rule seed LocalProduct.input := by
  have endStep : Rule system LocalProduct.input :=
    compose (setup a) (introduceBind LocalProduct.setup 76)
  have k := bindStep [Diagonal.cuts] (by decide) cutRows endStep
  have j := bindStep [Right.U,Right.P] (by decide) Iteration.Build.buildP k
  have i := bindStep [Right.L,Orbit.Q,X] (by decide) Iteration.Build.buildQ j
  have h := bindStep [R,segments] (by decide) (chooseG generator) i
  have m : Rule products ready := retain (parallelRules
    (Before.closure (Before.early a.interpolate (Overlap.agree a.transferCuts))) single)
  have f := bindStep [Stage.table] (by decide) table (compose m h)
  have e := bindStep [Stage.carrier,H,A,I,g] (by decide) carrier f
  have d := bindStep [Height.pool] (by decide) Pool.derive e
  have l : Rule restricted frame :=
    retain (parallelRules a.includeLevels (parallelRules a.restrictMap Escape.build))
  have b := bindStep [92,53] (by decide) maps (compose l d)
  exact compose (retain (LimitIndex.build a.limitTests)) (bindStep [30,91] (by decide) levelsAt b)


def segmentTree (a : Remaining) : Tree Direct.segmentInput := by
  have u := forgetBlock LocalProduct.free (build a) CopySeed.names (by decide)
  have s : Seq OpenB.context Direct.segmentGoal :=
    (Seq.mp.liftTree (CopySeed.underBackwards u)).mp CopySeed.collect
  exact PointSequence.closeSlots (Seq.weak (q:=ChainTail.result) s).intro.proof 10

def segment (a : Remaining) : Checked Direct.segmentInput := compile (segmentTree a)

theorem segmentPrf (a : Remaining) :
    B.Prf .zf (code (segmentTree a)) (toB Direct.segmentInput).code = true :=
  checked (segmentTree a)

def withTail (a : Remaining) (d : Checked Direct.readout) : B.UpperInput :=
  Direct.withTail (segment a) d

theorem upperCheck (a : Remaining) (d : Checked Direct.readout) :
    B.check .zf (withTail a d).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (withTail a d).correct

#check build
#print axioms build
#check segment
#print axioms segment
#check segmentPrf
#print axioms segmentPrf
#check withTail
#print axioms upperCheck
end LTF.C.Hilbert.C2.Geometry
