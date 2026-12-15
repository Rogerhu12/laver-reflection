import LTF.RULES.RankTailBoundedBudget
import LTF.RULES.InternalHorn

/-! Genuine finite tests of universal bodies.
The leaves are failed actual instantiation/self rows. Distribution
edges carry their real fresh Boolean guards. A test propagates one
and the same named value backwards to the original body, so the
catalogue budget suffices before the response mask is chosen.
A false universal bit alone is never a test. -/
namespace LTF.RULES.RankTail.FiniteTests
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h rows i originEnv body parent child base syntaxCut : M}

def Direct (P : M → Prop) (h rows i originEnv body : M) :=
  WF body ∧ ∃ head tail env key,
    FiniteCut.At rows head tail env ∧ FiniteResponses.Direct head tail ∧
    Assignment.Admissible (names h) env ∧
    Key.Graph (num 0) originEnv (atom 4 i body) key ∧
    Key.Graph (num 0) env head key ∧ ¬ Read P tail env

def Step (P : M → Prop) (h rows i originEnv parent child : M) :=
  ∃ left a b env key,
    parent = atom 3 left child ∧ WF left ∧ WF child ∧
    FiniteCut.At rows (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env ∧
    WF a ∧ WF b ∧ Absent i a ∧ Assignment.Admissible (names h) env ∧
    Key.Graph (num 0) originEnv (atom 4 i parent) key ∧
    Key.Graph (num 0) env (atom 4 i (atom 3 a b)) key ∧ Read P a env

def Rule (P : M → Prop) (h rows i originEnv premises parent : M) :=
  ∃ child, premises = pair child child ∧ Step P h rows i originEnv parent child

def Counter (P : M → Prop) (h values i originEnv body : M) :=
  ∃ value updated, lt value values ∧ names h value ∧
    Next originEnv i value updated ∧ ¬ Read P body updated

private theorem directLawDefined :
    Definable₂ (FiniteResponses.Direct (M := M)) := by
  unfold Definable₂ FiniteResponses.Direct
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;>
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and (app₁ NormImages.wfDefined (dt_var 0))
    apply dp_and
    · unfold Safe
      apply app₂ (RawRec.runDef (M := M) B.Raw.safe)
      · repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
    · unfold Subst
      apply app₂ (RawRec.runDef (M := M) B.Raw.subst)
      · repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_var
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_eq <;>
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · apply dp_eq <;> apply dt_var
    · exact app₁ NormImages.wfDefined (dt_var 0)

theorem directDefined (predicate : Definable P) (h rows i originEnv : M) :
    Definable (Direct P h rows i originEnv) := by
  unfold Definable Direct FiniteCut.At atom
  repeat' first
    | apply app₂ (Patch.defined predicate)
    | apply app₄ Key.defGraph
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ directLawDefined
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem stepDefined (predicate : Definable P) (h rows i originEnv : M) :
    Definable₂ (Step P h rows i originEnv) := by
  unfold Definable₂ Step FiniteCut.At Absent atom
  repeat' first
    | apply app₂ (Patch.defined predicate)
    | apply app₄ Key.defGraph
    | apply app₁ NormImages.wfDefined
    | apply SelfInner.admittedDef
    | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_not
    | apply dp_and
    | apply dp_ex

theorem ruleDefined (predicate : Definable P) (h rows i originEnv : M) :
    Definable₂ (Rule P h rows i originEnv) := by
  unfold Definable₂ Rule
  apply dp_ex
  exact dp_and (dp_eq (dt_var 1) (dt_pair (dt_var 0) (dt_var 0)))
    (app₂ (stepDefined predicate h rows i originEnv) (dt_var 2) (dt_var 0))

theorem counterDefined (predicate : Definable P) (h values i originEnv : M) :
    Definable (Counter P h values i originEnv) := by
  unfold Definable Counter
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_lt (dt_var 1) (dt_const values))
    (dp_and (app₁ (Tower.defined h) (dt_var 1))
      (dp_and (nextDef (dt_const originEnv) (dt_const i) (dt_var 1) (dt_var 0))
        (dp_not (app₂ (Patch.defined predicate) (dt_var 2) (dt_var 0)))))

private theorem selfBodyKey {a env value updated key : M}
    (formed : WF body)
    (root : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (aliasHead : Key.Graph (num 0) env (atom 4 i a) key)
    (lookup : Lookup env i value) (next : Next originEnv i value updated) :
    ∃ bodyKey, Key.Graph (num 0) updated body bodyKey ∧
      Key.Graph (num 0) env a bodyKey := by
  obtain ⟨scope,protectedKey,header,adds,sourceBody⟩ := root.all
  have alignedHead : Key.Graph (num 0) env (atom 4 i a)
      (atom 4 (Key.boundKey i) protectedKey) := by
    rw [header] at aliasHead
    exact aliasHead
  obtain ⟨other,otherScope,shape,otherAdds,otherBody⟩ := alignedHead.outputAll
  have sameBody : a = other := (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst other
  have aligned := otherBody.changeScope
    (fun index => (otherAdds index).trans (adds index).symm)
  have unchanged : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨firstKey,first⟩ := Key.total updated body (num 0)
  obtain ⟨secondKey,second⟩ := Key.total env a (num 0)
  have same := Key.release formed adds next.1 unchanged sourceBody aligned first second
  exact ⟨firstKey,first,same.symm ▸ second⟩

/-- A primitive test supplies the actual value of an actual named
coordinate. It is bounded from the preselected catalogue window. -/
theorem Direct.counter {sourceCut nodes points : M}
    (budget : BoundedResponses.Budget sourceCut rows nodes points)
    (failed : Direct P h rows i originEnv body) :
    Counter P h (prefixWitnessLimit nodes) i originEnv body := by
  obtain ⟨formed,head,tail,env,key,row,law,typed,root,aliasHead,denied⟩ := failed
  rcases law with ⟨j,name,a,shape,wf,safe,sub⟩ | ⟨j,a,shape,tailShape,wf⟩
  · subst head
    have binders := Patch.sameBinder root aliasHead
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup env name
    have below := BoundedResponses.lookupBelow (budget.headPoint row) lookup
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    obtain ⟨bodyKey,first,second⟩ :=
      Patch.instantiateAlias formed wf root aliasHead safe sub lookup next
    exact ⟨value,updated,below,typed name value lookup,next,fun yes =>
      denied ((Patch.readAt second).mpr ((Patch.readAt first).mp yes))⟩
  · subst head tail
    have binders := Patch.sameBinder root aliasHead
    subst j
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup env i
    have below := BoundedResponses.lookupBelow (budget.headPoint row) lookup
    obtain ⟨updated,next⟩ := Choice.nextExists originEnv i value
    obtain ⟨bodyKey,first,second⟩ := selfBodyKey formed root aliasHead lookup next
    exact ⟨value,updated,below,typed i value lookup,next,fun yes =>
      denied ((Patch.readAt second).mpr ((Patch.readAt first).mp yes))⟩

theorem Step.smaller (edge : Step P h rows i originEnv parent child) :
    lt child parent := by
  obtain ⟨left,a,b,env,key,shape,rest⟩ := edge
  rw [shape]
  exact Choice.rightSmall 3 left child

/-- Distribution only propagates a supplied real test. All fresh
guards are evaluated in the same Boolean reading, and the endpoint
value and least update remain unchanged. -/
theorem Step.counter {values : M}
    (predicate : Definable P)
    (edge : Step P h rows i originEnv parent child)
    (failed : Counter P h values i originEnv child) :
    Counter P h values i originEnv parent := by
  obtain ⟨left,a,b,env,key,shape,wl,wc,row,wa,wb,fresh,typed,
    root,aliasHead,condition⟩ := edge
  obtain ⟨otherLeft,otherRight,targetKey,otherShape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead root aliasHead
  have shapes := shape.symm.trans otherShape
  have rightEqual : child = otherRight :=
    (pair_inj (pair_inj (pair_inj shapes).2).2).1
  subst otherRight
  have formed : WF parent := shape.symm ▸ RawTree.wfImpIntro wl wc
  have identity : Conditional.Responds P h i parent originEnv parent originEnv :=
    Conditional.reflexive
  have displayed := identity.alias formed root aliasHead
  have dropped := displayed.drop predicate wa fresh condition
  have response := dropped.alias wb aliasTarget rootTarget
  obtain ⟨value,updated,below,domain,next,denied⟩ := failed
  exact ⟨value,updated,below,domain,next,fun yes =>
    denied (response value updated updated domain next next yes)⟩

/-- Actual internal codes for primitive tests and their finite
backward closure. No enumeration of a nonstandard path is assumed. -/
theorem compile (predicate : Definable P) (h rows i originEnv syntaxCut : M) :
    ∃ base tests,
      (∀ body, bit base body ↔ lt body syntaxCut ∧ Direct P h rows i originEnv body) ∧
      (∀ body, bit tests body ↔
        InternalHorn.Derived (Rule P h rows i originEnv) base syntaxCut body) ∧
      InternalHorn.Closed (Rule P h rows i originEnv) base syntaxCut tests := by
  have defined : Definable (fun body => lt body syntaxCut ∧
      Direct P h rows i originEnv body) :=
    dp_and (dp_lt (dt_var 0) (dt_const syntaxCut))
      (app₁ (directDefined predicate h rows i originEnv) (dt_var 0))
  obtain ⟨base,records,_⟩ := Names.code_of defined syntaxCut (fun _ yes => yes.1)
  obtain ⟨tests,derived,closed⟩ :=
    InternalHorn.least (ruleDefined predicate h rows i originEnv) base syntaxCut
  exact ⟨base,tests,records,derived,closed⟩

/-- A whole internal test derivation reduces to one original body
query. There is no dependence on the derivation's code in the value
bound, and no repeated growth of the assignment between edges. -/
theorem counter {sourceCut nodes points : M}
    (predicate : Definable P)
    (budget : BoundedResponses.Budget sourceCut rows nodes points)
    (initial : ∀ body, lt body syntaxCut → bit base body →
      Direct P h rows i originEnv body)
    (tested : InternalHorn.Derived (Rule P h rows i originEnv) base syntaxCut body) :
    Counter P h (prefixWitnessLimit nodes) i originEnv body := by
  apply InternalHorn.invariant (counterDefined predicate h (prefixWitnessLimit nodes) i originEnv)
    (fun body small hit => (initial body small hit).counter budget) ?_ tested
  intro first second parent small rule firstCounter secondCounter
  obtain ⟨child,equal,edge⟩ := rule
  have same : first = child := (pair_inj equal).1
  exact edge.counter predicate (same ▸ firstCounter)

/-- Consume the fixed original positive row using its whole body
force at that single bounded query and the given exact lower table.
Neither the mask nor the table is reselected along the test. -/
theorem exclude {sourceCut nodes points challenge p s u v r table : M}
    (predicate : Definable P)
    (budget : BoundedResponses.Budget sourceCut rows nodes points)
    (initial : ∀ body, lt body syntaxCut → bit base body →
      Direct P h rows i originEnv body)
    (source : Mask h challenge p s)
    (marked : mark p (atom 4 i body) originEnv)
    (rank : KeyDegree.Degree (atom 4 i body) r)
    (typed : Assignment.Admissible (names h) originEnv)
    (small : lt (pair (atom 4 i body) originEnv) sourceCut)
    (large : le (prefixWitnessLimit nodes) challenge)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (joint : GlobalFiniteTable h u v points table)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) points → (Read P c e ↔ mark table c e))
    (tested : InternalHorn.Derived (Rule P h rows i originEnv) base syntaxCut body) :
    False := by
  obtain ⟨value,updated,below,domain,next,denied⟩ :=
    counter predicate budget initial tested
  have query := budget.allUpdates i body originEnv value updated
    (budget.sourcePoint small) below next
  have yes := FiniteResponses.parentResponse source marked rank typed domain
    (.inl (lt_of_lt_of_le below large)) next left right joint query
  have formed : WF body := NormImages.wfAll (source.formed (.inl marked))
  exact denied ((matching body updated formed
    (Assignment.preserves typed domain next.1) query).mpr yes)

#print axioms compile
#print axioms Direct.counter
#print axioms Step.counter
#print axioms counter
#print axioms exclude
end LTF.RULES.RankTail.FiniteTests
