import LTF.RULES.RankTailBodyRestore
import LTF.RULES.RankTailWindowFiniteCounter

/-! Transfer the existing internal finite counterrequest derivation
to a new signed candidate when the original body is strictly below
the changed degree. Intermediate aliases and substituted direct
tails stay in the same body family. Genuine negative endpoints are
read from the new candidate's actual earlier windows.

The universal head itself may have degree above the changed degree.
No old-head truth, new-to-old falsehood, full update-box matching,
or persistence of an arbitrary finite Mask is assumed. -/
namespace LTF.RULES.RankTail.BodyRestore
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p s plan top bound oldZ newZ raised chosen root rootEnv : M}
variable {rows ceiling bottom i originEnv body parent child base syntaxCut : M}
variable {a e f j key : M}

/-- Body rank belongs to the actual universal key, even when its
representatives have different source syntax or environments. -/
theorem familyAcross
    (formed : WF a)
    (origin : Key.Graph (num 0) e (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) f (atom 4 j a) key)
    (member : RankSlice.Family raised body) :
    RankSlice.Family raised a := by
  obtain ⟨wf,d,rank,small⟩ := member
  exact bodyFamily formed aliasHead ⟨i,body,e,d,wf,rank,small,origin⟩

/-- A primitive old failed tail is still a genuine failed tail
after recoding. Safe raw substitution preserves its body family. -/
theorem directAcross
    (agreement : ∀ c e, RankSlice.Family raised c →
      (Read Q c e ↔ Read P c e))
    (member : RankSlice.Family raised body)
    (failed : FiniteTests.Direct P h rows i originEnv body) :
    FiniteTests.Direct Q h rows i originEnv body := by
  obtain ⟨formed,head,tail,env,output,row,law,typed,origin,aliasHead,denied⟩ :=
    failed
  refine ⟨formed,head,tail,env,output,row,law,typed,origin,aliasHead,?_⟩
  have covered : RankSlice.Family raised tail := by
    rcases law with ⟨binder,name,a,shape,wf,safe,sub⟩ |
      ⟨binder,a,shape,tailShape,wf⟩
    · subst head
      exact (familyAcross wf origin aliasHead member).substitution safe sub
    · subst head tail
      exact familyAcross wf origin aliasHead member
  exact fun yes => denied ((agreement tail env covered).mp yes)

/-- The canonical right child and the actual alias guard remain
strictly below the same changed degree. Every record, graph and
environment in the old step is retained literally. -/
theorem stepAcross
    (agreement : ∀ c e, RankSlice.Family raised c →
      (Read Q c e ↔ Read P c e))
    (member : RankSlice.Family raised parent)
    (edge : FiniteTests.Step P h rows i originEnv parent child) :
    RankSlice.Family raised child ∧
      FiniteTests.Step Q h rows i originEnv parent child := by
  obtain ⟨left,a,b,env,output,shape,wl,wc,row,wa,wb,fresh,typed,
    origin,aliasHead,condition⟩ := edge
  have children : RankSlice.Family raised left ∧ RankSlice.Family raised child :=
    (shape ▸ member).implication
  have other := familyAcross (RawTree.wfImpIntro wa wb) origin aliasHead member
  exact ⟨children.2,
    left,a,b,env,output,shape,wl,wc,row,wa,wb,fresh,typed,origin,aliasHead,
    (agreement a env other.implication.1).mpr condition⟩

/-- PA induction on the actual Horn derivation. The invariant is
conditional on the body's degree, so unrelated base entries do not
need to belong to that family. Negative endpoints use the new
candidate and the same actual negative support. -/
theorem counterAcross
    {seed n start nodes points challenge : M}
    (first : LocalObstruction.Window.First
      (Coded.Terminal newZ) h plan top)
    (candidate : Coded.Candidate h p s plan top bound newZ)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (lower : lt ceiling first.degree)
    (agreement : ∀ c e, RankSlice.Family raised c →
      (Read (Coded.Terminal newZ) c e ↔ Read P c e))
    (records : ∀ a, lt a syntaxCut → bit base a →
      FiniteExit.Endpoint P h s plan top rows ceiling bottom i originEnv a)
    (tested : InternalHorn.Derived
      (FiniteTests.Rule P h rows i originEnv) base syntaxCut body)
    (member : RankSlice.Family raised body) :
    FiniteTests.Counter (Coded.Terminal newZ) h
      (prefixWitnessLimit nodes) i originEnv body := by
  let R := fun a : M => RankSlice.Family raised a →
    FiniteTests.Counter (Coded.Terminal newZ) h
      (prefixWitnessLimit nodes) i originEnv a
  have defined : Definable R := by
    unfold Definable R
    exact dp_imp
      (app₁ (RankSlice.familyDefined raised) (dt_var 0))
      (app₁ (FiniteTests.counterDefined (Coded.terminalDefined newZ)
        h (prefixWitnessLimit nodes) i originEnv) (dt_var 0))
  have result : R body := by
    apply InternalHorn.invariant defined ?_ ?_ tested
    · intro a small present covered
      rcases records a small present with direct | negative
      · exact (directAcross agreement covered direct).counter budget
      · obtain ⟨wf,q,output,rank,rankRoom,point,origin,negativeSource⟩ := negative
        obtain ⟨value,updated,valueSmall,domain,next,denied⟩ :=
          FiniteExit.negativeBeforeFirst first candidate source built within
            atBottom wf rank (lt_of_le_of_lt rankRoom lower) origin negativeSource
        have room : le (prefixWitnessLimit bottom) (prefixWitnessLimit nodes) :=
          witnessLimitBelow budget.1 budget.1
        exact ⟨value,updated,lt_of_lt_of_le valueSmall room,domain,next,denied⟩
    · intro left right parent small rule leftTest rightTest covered
      obtain ⟨child,equal,edge⟩ := rule
      have same : left = child := (pair_inj equal).1
      obtain ⟨childCovered,newEdge⟩ := stepAcross agreement covered edge
      have childTest : R child := same ▸ leftTest
      exact newEdge.counter (Coded.terminalDefined newZ) (childTest childCovered)
  exact result member

/-- Use one original unrestricted maximum to produce the finite
test tree, then interpret that very tree in the new candidate.
Only the body's degree is restricted; its universal head can be
above the raised degree. -/
theorem falseAcross
    {seed n start nodes points challenge q : M}
    (first : LocalObstruction.Window.First
      (Coded.Terminal newZ) h plan top)
    (best : Coded.Best h p s plan top bound oldZ)
    (candidate : Coded.Candidate h p s plan top bound newZ)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (agreement : ∀ c e, RankSlice.Family raised c →
      (Read (Coded.Terminal newZ) c e ↔ Read (Coded.Terminal oldZ) c e))
    (member : RankSlice.Family raised body)
    (rank : Degree (atom 4 i body) q) (lower : lt q first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Read (Coded.Terminal oldZ) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal newZ) h
      (prefixWitnessLimit nodes) i originEnv body := by
  obtain ⟨base,tests,records,derived,closed,hit⟩ :=
    FiniteExit.fromFalse (ceiling := q) best built within atBottom keys catalog
      member.1 rank (lt_trans lower first.below) (le_refl q) origin point denied
  exact counterAcross first candidate source built within atBottom budget lower
    agreement (fun a small present => ((records a).mp present).2)
    ((derived body).mp hit) member

/-- The restored reading supplies the previously missing
new-false to old-false implication for this entire mixed-body
class. No such implication is claimed for the ordinary patch. -/
theorem restoredCounter
    {seed n start nodes points challenge q : M}
    (first : LocalObstruction.Window.First
      (Coded.Terminal newZ) h plan top)
    (best : Coded.Best h p s plan top bound oldZ)
    (candidate : Coded.Candidate h p s plan top bound newZ)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (same : ∀ output, Coded.Terminal newZ output ↔
      Terminal (Coded.Terminal oldZ) h p plan top raised chosen output)
    (formed : WF root) (rootRank : Degree root raised)
    (rootGraph : Key.Graph (num 0) rootEnv root chosen)
    (member : RankSlice.Family raised body)
    (rank : Degree (atom 4 i body) q) (lower : lt q first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Read (Coded.Terminal newZ) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal newZ) h
      (prefixWitnessLimit nodes) i originEnv body := by
  have predicates : Coded.Terminal newZ =
      Terminal (Coded.Terminal oldZ) h p plan top raised chosen :=
    funext fun output => propext (same output)
  have agreement : ∀ c e, RankSlice.Family raised c →
      (Read (Coded.Terminal newZ) c e ↔ Read (Coded.Terminal oldZ) c e) := by
    intro c e covered
    rw [predicates]
    exact lowerRead (Coded.terminalDefined oldZ) formed rootRank rootGraph
      (RankBoolean.base covered)
  have low : BodyLow raised key := by
    obtain ⟨wf,d,bodyRank,small⟩ := member
    exact ⟨i,body,originEnv,d,wf,bodyRank,small,origin⟩
  have oldDenied : ¬ Read (Coded.Terminal oldZ) (atom 4 i body) originEnv := by
    intro previous
    have oldRead : Truncate.Read (Coded.Terminal oldZ)
        (atom 4 i body) originEnv :=
      (Truncate.readAt origin).mpr ((Patch.readAt origin).mp previous)
    have restoredRead := restored (h := h) (p := p) (plan := plan)
      (top := top) (r := raised) (chosen := chosen)
      (Coded.terminalDefined oldZ) origin low oldRead
    have current : Truncate.Read (Coded.Terminal newZ)
        (atom 4 i body) originEnv := by
      rw [predicates]
      exact restoredRead
    exact denied ((Patch.readAt origin).mpr ((Truncate.readAt origin).mp current))
  exact falseAcross first best candidate source built within atBottom keys catalog
    budget agreement member rank lower origin point oldDenied

#print axioms familyAcross
#print axioms directAcross
#print axioms stepAcross
#print axioms counterAcross
#print axioms falseAcross
#print axioms restoredCounter
end LTF.RULES.RankTail.BodyRestore
