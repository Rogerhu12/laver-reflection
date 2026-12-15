import LTF.RULES.RankTailDef
import LTF.RULES.RankTailInstCounter
import LTF.RULES.RankTailPatchDist

/-! A conditional repair retains one original universal body.
False descendants are compared by their real structural degrees.
The least descendant has no further distribution obstruction:
every such obstruction would give a strictly smaller false
descendant of the same original body.

The selection quantifies over all internal source codes and admitted
assignments. It does not assert that its witnesses fit a preselected
finite query window or a mask challenge. -/
namespace LTF.RULES.RankTail.Conditional
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h i sourceBody sourceEnv a b c e f r q key x e' f' : M}

/-- The same actual value is substituted into both bodies. The
implication uses one fixed Boolean reading throughout. -/
def Responds (P : M → Prop) (h i sourceBody sourceEnv body env : M) :=
  ∀ x sourceUpdate targetUpdate, names h x →
    Next sourceEnv i x sourceUpdate → Next env i x targetUpdate →
      (Read P sourceBody sourceUpdate → Read P body targetUpdate)

def Descendant (P : M → Prop) (h i sourceBody sourceEnv body env degree : M) :=
  WF body ∧ Assignment.Admissible (names h) env ∧
    Degree (atom 4 i body) degree ∧ ¬ Read P (atom 4 i body) env ∧
      Responds P h i sourceBody sourceEnv body env

def PossibleDegree (P : M → Prop) (h i sourceBody sourceEnv degree : M) :=
  ∃ body env, Descendant P h i sourceBody sourceEnv body env degree

theorem respondsDefined (predicate : Definable P) (h i sourceBody sourceEnv : M) :
    Definable₂ (Responds P h i sourceBody sourceEnv) := by
  unfold Definable₂ Responds
  apply dp_all
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 2))
    (dp_imp
      (_root_.LTF.RULES.RankTail.nextDef
        (dt_const sourceEnv) (dt_const i) (dt_var 2) (dt_var 1))
      (dp_imp
        (_root_.LTF.RULES.RankTail.nextDef
          (dt_var 4) (dt_const i) (dt_var 2) (dt_var 0))
        (dp_imp
          (app₂ (Patch.defined predicate) (dt_const sourceBody) (dt_var 1))
          (app₂ (Patch.defined predicate) (dt_var 3) (dt_var 0)))))

theorem possibleDefined (predicate : Definable P) (h i sourceBody sourceEnv : M) :
    Definable (PossibleDegree P h i sourceBody sourceEnv) := by
  unfold Definable PossibleDegree Descendant atom
  repeat' first
    | apply app₂ (respondsDefined predicate h i sourceBody sourceEnv)
    | apply app₂ (Patch.defined predicate)
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply SelfInner.admittedDef
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_not
    | apply dp_and
    | apply dp_ex

structure Minimal (P : M → Prop) (h i sourceBody sourceEnv : M) where
  body : M
  env : M
  degree : M
  key : M
  descendant : Descendant P h i sourceBody sourceEnv body env degree
  graph : Key.Graph (num 0) env (atom 4 i body) key
  least : ∀ c f q, Descendant P h i sourceBody sourceEnv c f q → ¬ lt q degree

/-- The minimization is actual PA leastness, with no finite list of
candidate descendants supplied as an additional hypothesis. -/
theorem choose (predicate : Definable P)
    (existsOne : Descendant P h i sourceBody sourceEnv a e r) :
    Nonempty (Minimal P h i sourceBody sourceEnv) := by
  obtain ⟨degree,⟨body,env,descendant⟩,least⟩ :=
    Names.least (possibleDefined predicate h i sourceBody sourceEnv)
      r ⟨a,e,existsOne⟩
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i body) (num 0)
  exact ⟨{
    body := body
    env := env
    degree := degree
    key := key
    descendant := descendant
    graph := graph
    least := fun c f q source lower => least q lower ⟨c,f,source⟩
  }⟩

theorem Responds.drop (source : Responds P h i sourceBody sourceEnv (atom 3 a b) e)
    (predicate : Definable P) (wf : WF a) (fresh : Absent i a)
    (condition : Read P a e) : Responds P h i sourceBody sourceEnv b e := by
  intro x sourceUpdate targetUpdate domain sourceNext targetNext trueSource
  have whole := source x sourceUpdate targetUpdate domain sourceNext targetNext trueSource
  exact (Patch.implication predicate a b targetUpdate).mp whole
    ((Patch.fresh wf fresh targetNext.1).mp condition)

theorem reflexive : Responds P h i sourceBody sourceEnv sourceBody sourceEnv := by
  intro x sourceUpdate targetUpdate _ sourceNext targetNext trueSource
  have same := Choice.nextUnique sourceNext targetNext
  exact same ▸ trueSource

theorem fromDistribution (predicate : Definable P)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (admitted : Assignment.Admissible (names h) e)
    (condition : Read P a e) (falseTarget : ¬ Read P (atom 4 i b) e) :
    Nonempty (Minimal P h i (atom 3 a b) e) := by
  obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i b)
  exact choose predicate
    ⟨wb,admitted,rank,falseTarget,reflexive.drop predicate wa fresh condition⟩

private theorem release (wf : WF a)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) f (atom 4 i b) key)
    (left : Next e i x e') (right : Next f i x f') :
    ∃ bodyKey, Key.Graph (num 0) e' a bodyKey ∧
      Key.Graph (num 0) f' b bodyKey := by
  obtain ⟨scope,bodyKey,rfl,adds,firstBody⟩ := first.all
  obtain ⟨d,otherScope,same,otherAdds,secondBody⟩ := second.outputAll
  have bodies : b = d := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst d
  have aligned := secondBody.changeScope
    (fun n => (otherAdds n).trans (adds n).symm)
  obtain ⟨leftKey,leftGraph⟩ := Key.total e' a (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total f' b (num 0)
  have equal := Key.release wf adds left.1 right.1
    firstBody aligned leftGraph rightGraph
  exact ⟨leftKey,leftGraph,equal.symm ▸ rightGraph⟩

/-- A change of source spelling of the selected universal retains
the same conditional response, by release at the actual shared value. -/
theorem Responds.alias (source : Responds P h i sourceBody sourceEnv a e)
    (wf : WF a)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) f (atom 4 i b) key) :
    Responds P h i sourceBody sourceEnv b f := by
  intro x sourceUpdate targetUpdate domain sourceNext targetNext trueSource
  obtain ⟨middle,middleNext⟩ := Choice.nextExists e i x
  have trueMiddle := source x sourceUpdate middle domain sourceNext middleNext trueSource
  obtain ⟨bodyKey,leftGraph,rightGraph⟩ :=
    release wf first second middleNext targetNext
  exact (Patch.readAt rightGraph).mpr ((Patch.readAt leftGraph).mp trueMiddle)

/-- Any reading which preserves the strict lower Boolean hull has
all distribution clauses whose major is the selected key. The proof
constructs the smaller false descendant explicitly and contradicts
the actual least-degree choice. -/
theorem Minimal.ownDistributionOfAgreement
    (selected : Minimal P h i sourceBody sourceEnv)
    (predicate : Definable P) {Q : M → Prop} (newPredicate : Definable Q)
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Read Q c f ↔ Read P c f))
    {j a b f : M}
    (wa : WF a) (wb : WF b) (fresh : Absent j a)
    (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j (atom 3 a b)) selected.key) :
    Read Q (atom 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b))) f := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  obtain ⟨majorDegree,majorRank⟩ := KeyDegree.total (atom 4 i (atom 3 a b))
  have same := Key.measureCoincide
    (RawTree.wfAllIntro i selected.descendant.1)
    selected.graph graph selected.descendant.2.2.1 majorRank
  have consequent : RankBoolean.Hull selected.degree (atom 3 a (atom 4 i b)) := by
    have lower := DistRank.consequent wa wb majorRank
    rwa [← same] at lower
  have children := RankBoolean.implication consequent
  apply (Patch.implication newPredicate (atom 4 i (atom 3 a b))
    (atom 3 a (atom 4 i b)) f).mpr
  intro _
  apply (Patch.implication newPredicate a (atom 4 i b) f).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  have oldCondition : Read P a f := (agreement a f children.1).mp condition
  have oldDenied : ¬ Read P (atom 4 i b) f :=
    fun yes => denied ((agreement (atom 4 i b) f children.2).mpr yes)
  have aliasResponse :=
    selected.descendant.2.2.2.2.alias selected.descendant.1 selected.graph graph
  have response := aliasResponse.drop predicate wa fresh oldCondition
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i b)
  have smaller : lt targetDegree selected.degree := by
    have lower := DistRank.targetBelow majorRank targetRank
    rwa [← same] at lower
  exact selected.least b f targetDegree
    ⟨wb,admitted,targetRank,oldDenied,response⟩ smaller

/-- The actual critical patch supplies the required hull comparison.
No assumption that the old distribution row was true is needed. -/
theorem Minimal.ownDistribution
    (selected : Minimal P h i sourceBody sourceEnv)
    (predicate : Definable P)
    {j a b f : M}
    (wa : WF a) (wb : WF b) (fresh : Absent j a)
    (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j (atom 3 a b)) selected.key) :
    Read (Patch.Terminal P selected.degree selected.key)
      (atom 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b))) f :=
  selected.ownDistributionOfAgreement predicate
    (Patch.terminalDefined predicate selected.degree selected.key)
    (fun _ _ member => Patch.lowerRead predicate
      (RawTree.wfAllIntro i selected.descendant.1)
      selected.descendant.2.2.1 selected.graph member)
    wa wb fresh admitted graph

/-- A failed instance of the selected key gives a concrete false
query of the original retained body. The witness is the actual value
of the instance's named variable, with two genuine least updates. -/
theorem Minimal.ownInstanceCounterOfAgreement
    (selected : Minimal P h i sourceBody sourceEnv)
    (predicate : Definable P) {Q : M → Prop} (newPredicate : Definable Q)
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Read Q c f ↔ Read P c f))
    {j y a d f : M}
    (wf : WF a) (safe : Safe j y a) (sub : Subst j y a d)
    (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j a) selected.key)
    (failed : ¬ Read Q (KeyTruth.instCode j a d) f) :
    ∃ value sourceUpdate targetUpdate,
      Lookup f y value ∧ names h value ∧
      Next sourceEnv i value sourceUpdate ∧
      Next selected.env i value targetUpdate ∧
      ¬ Read P sourceBody sourceUpdate ∧ ¬ Read P selected.body targetUpdate := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  obtain ⟨aliasDegree,aliasRank⟩ := KeyDegree.total (atom 4 i a)
  have same := Key.measureCoincide
    (RawTree.wfAllIntro i selected.descendant.1)
    selected.graph graph selected.descendant.2.2.1 aliasRank
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total d
  have member : RankSlice.Family selected.degree d := by
    have lower := KeyDegree.substitutedBelow wf safe sub aliasRank targetRank
    refine ⟨RawTree.substWF wf sub,targetDegree,targetRank,?_⟩
    rwa [← same] at lower
  have falseTarget : ¬ Read P d f := by
    intro yes
    have newYes := (agreement d f (RankBoolean.base member)).mpr yes
    exact failed ((Patch.implication newPredicate (atom 4 i a) d f).mpr
      (fun _ => newYes))
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup f y
  have domain : names h value := admitted y value lookup
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨targetUpdate,targetNext⟩ := Choice.nextExists selected.env i value
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias selected.descendant.1 wf selected.graph graph
      safe sub lookup targetNext
  have falseMiddle : ¬ Read P selected.body targetUpdate := fun yes =>
    falseTarget ((Patch.readAt targetGraph).mpr ((Patch.readAt bodyGraph).mp yes))
  have falseSource : ¬ Read P sourceBody sourceUpdate := fun yes =>
    falseMiddle
      (selected.descendant.2.2.2.2 value sourceUpdate targetUpdate
        domain sourceNext targetNext yes)
  exact ⟨value,sourceUpdate,targetUpdate,lookup,domain,sourceNext,targetNext,
    falseSource,falseMiddle⟩

theorem Minimal.ownInstanceCounter
    (selected : Minimal P h i sourceBody sourceEnv)
    (predicate : Definable P)
    {j y a d f : M}
    (wf : WF a) (safe : Safe j y a) (sub : Subst j y a d)
    (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j a) selected.key)
    (failed : ¬ Read (Patch.Terminal P selected.degree selected.key)
      (KeyTruth.instCode j a d) f) :
    ∃ value sourceUpdate targetUpdate,
      Lookup f y value ∧ names h value ∧
      Next sourceEnv i value sourceUpdate ∧
      Next selected.env i value targetUpdate ∧
      ¬ Read P sourceBody sourceUpdate ∧ ¬ Read P selected.body targetUpdate :=
  selected.ownInstanceCounterOfAgreement predicate
    (Patch.terminalDefined predicate selected.degree selected.key)
    (fun _ _ member => Patch.lowerRead predicate
      (RawTree.wfAllIntro i selected.descendant.1)
      selected.descendant.2.2.1 selected.graph member)
    wf safe sub admitted graph failed

#print axioms possibleDefined
#print axioms choose
#print axioms fromDistribution
#print axioms Minimal.ownDistribution
#print axioms Minimal.ownInstanceCounter
end LTF.RULES.RankTail.Conditional
