import LTF.RULES.DistSyntax
import LTF.RULES.RankTailConditionalChoice

/-! Conditional choice in one finite syntax interval at one assignment.
Same-key distribution aliases project to proper right children in the
original spelling. No challenge-bound claim is made by this projection. -/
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
variable {h i sourceBody sourceEnv a b c e f r q key : M}

theorem rebind {scope body bodyKey : M}
    (adds : Aliases.Adds (num 0) i scope)
    (graph : Key.Graph scope e body bodyKey) :
    Key.Graph (num 0) e (atom 4 i body) (atom 4 (Key.boundKey i) bodyKey) := by
  obtain ⟨output,whole⟩ := Key.total e (atom 4 i body) (num 0)
  obtain ⟨otherScope,otherKey,equal,otherAdds,otherGraph⟩ := whole.all
  have moved := otherGraph.changeScope
    (fun n => (otherAdds n).trans (adds n).symm)
  have same := Key.unique moved graph
  have outputEqual : output = atom 4 (Key.boundKey i) bodyKey := by
    rwa [same] at equal
  exact outputEqual ▸ whole

theorem rightHead
    (first : Key.Graph (num 0) e (atom 4 i c) key)
    (second : Key.Graph (num 0) f (atom 4 i (atom 3 a b)) key) :
    ∃ left right targetKey, c = atom 3 left right ∧
      Key.Graph (num 0) e (atom 4 i right) targetKey ∧
      Key.Graph (num 0) f (atom 4 i b) targetKey := by
  obtain ⟨aliasScope,bodyKey,header,aliasAdds,aliasBody⟩ := second.all
  obtain ⟨leftKey,rightKey,bodyEqual,_,aliasRight⟩ := aliasBody.imp
  have root : Key.Graph (num 0) e (atom 4 i c)
      (atom 4 (Key.boundKey i) (atom 3 leftKey rightKey)) := by
    rw [header,bodyEqual] at first
    exact first
  obtain ⟨d,scope,same,adds,bodyGraph⟩ := root.outputAll
  have bodies : c = d := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst d
  obtain ⟨left,right,shape,_,rightGraph⟩ := bodyGraph.outputImp
  exact ⟨left,right,atom 4 (Key.boundKey i) rightKey,shape,
    rebind adds rightGraph,rebind aliasAdds aliasRight⟩

def BoundedDegree (P : M → Prop) (h i sourceBody sourceEnv degree : M) :=
  ∃ body, lt body sourceBody ∧
    Descendant P h i sourceBody sourceEnv body sourceEnv degree

theorem boundedDefined (predicate : Definable P) (h i sourceBody sourceEnv : M) :
    Definable (BoundedDegree P h i sourceBody sourceEnv) := by
  unfold Definable BoundedDegree Descendant atom
  repeat' first
    | apply app₂ (respondsDefined predicate h i sourceBody sourceEnv)
    | apply app₂ (Patch.defined predicate)
    | apply app₁ NormImages.wfDefined
    | apply app₂ KeyDegree.defined
    | apply SelfInner.admittedDef
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_ex

structure BoundedMinimal (P : M → Prop) (h i sourceBody sourceEnv : M) where
  body : M
  degree : M
  key : M
  below : lt body sourceBody
  descendant : Descendant P h i sourceBody sourceEnv body sourceEnv degree
  graph : Key.Graph (num 0) sourceEnv (atom 4 i body) key
  least : ∀ c q, lt c sourceBody →
    Descendant P h i sourceBody sourceEnv c sourceEnv q → ¬ lt q degree

theorem chooseBounded (predicate : Definable P) (small : lt a sourceBody)
    (candidate : Descendant P h i sourceBody sourceEnv a sourceEnv r) :
    Nonempty (BoundedMinimal P h i sourceBody sourceEnv) := by
  obtain ⟨degree,⟨body,below,descendant⟩,least⟩ :=
    Names.least (boundedDefined predicate h i sourceBody sourceEnv)
      r ⟨a,small,candidate⟩
  obtain ⟨key,graph⟩ := Key.total sourceEnv (atom 4 i body) (num 0)
  exact ⟨{
    body := body
    degree := degree
    key := key
    below := below
    descendant := descendant
    graph := graph
    least := fun c q small source lower => least q lower ⟨c,small,source⟩
  }⟩

theorem BoundedMinimal.degreeLe
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    (small : lt a sourceBody)
    (candidate : Descendant P h i sourceBody sourceEnv a sourceEnv r) :
    le selected.degree r :=
  le_of_not_lt (selected.least a r small candidate)

theorem boundedFromDistribution (predicate : Definable P)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (admitted : Assignment.Admissible (names h) e)
    (condition : Read P a e) (falseTarget : ¬ Read P (atom 4 i b) e) :
    Nonempty (BoundedMinimal P h i (atom 3 a b) e) := by
  obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i b)
  exact chooseBounded predicate (Choice.rightSmall 3 a b)
    ⟨wb,admitted,rank,falseTarget,reflexive.drop predicate wa fresh condition⟩

/-- The smaller descendant is returned to the original assignment
and is a proper child of the selected source body. Consequently it
is still in the same internally finite candidate family. -/
theorem BoundedMinimal.ownDistributionOfAgreement
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    (predicate : Definable P) {Q : M → Prop} (newPredicate : Definable Q)
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Read Q c f ↔ Read P c f))
    {j a b f : M}
    (wa : WF a) (wb : WF b) (fresh : Absent j a)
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
  obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
    rightHead selected.graph graph
  have sourceChildren : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ selected.descendant.1)
  have short : lt right selected.body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have below : lt right sourceBody := lt_trans short selected.below
  have targetDenied : ¬ Read P (atom 4 i right) sourceEnv := fun yes =>
    oldDenied ((Patch.readAt aliasTarget).mpr ((Patch.readAt rootTarget).mp yes))
  have aliasResponse :=
    selected.descendant.2.2.2.2.alias selected.descendant.1 selected.graph graph
  have dropped := aliasResponse.drop predicate wa fresh oldCondition
  have response := dropped.alias wb aliasTarget rootTarget
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i right)
  have rootRank : Degree (atom 4 i (atom 3 left right)) selected.degree :=
    shape ▸ selected.descendant.2.2.1
  have smaller := DistRank.targetBelow rootRank targetRank
  exact selected.least right targetDegree below
    ⟨sourceChildren.2,selected.descendant.2.1,targetRank,targetDenied,response⟩ smaller

theorem BoundedMinimal.ownDistribution
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    (predicate : Definable P)
    {j a b f : M}
    (wa : WF a) (wb : WF b) (fresh : Absent j a)
    (graph : Key.Graph (num 0) f (atom 4 j (atom 3 a b)) selected.key) :
    Read (Patch.Terminal P selected.degree selected.key)
      (atom 3 (atom 4 j (atom 3 a b)) (atom 3 a (atom 4 j b))) f :=
  selected.ownDistributionOfAgreement predicate
    (Patch.terminalDefined predicate selected.degree selected.key)
    (fun _ _ member => Patch.lowerRead predicate
      (RawTree.wfAllIntro i selected.descendant.1)
      selected.descendant.2.2.1 selected.graph member)
    wa wb fresh graph

/-- With the fixed source assignment, the selected body and the
original body use exactly the same least update. The conclusion is
an old-reading counterquery, not a negative semantic certificate. -/
theorem BoundedMinimal.ownInstanceCounterOfAgreement
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    (predicate : Definable P) {Q : M → Prop} (newPredicate : Definable Q)
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Read Q c f ↔ Read P c f))
    {j y a d f : M}
    (wf : WF a) (safe : Safe j y a) (sub : Subst j y a d)
    (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j a) selected.key)
    (failed : ¬ Read Q (KeyTruth.instCode j a d) f) :
    ∃ value updated, Lookup f y value ∧ names h value ∧
      Next sourceEnv i value updated ∧
      ¬ Read P sourceBody updated ∧ ¬ Read P selected.body updated := by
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
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias selected.descendant.1 wf selected.graph graph
      safe sub lookup next
  have falseMiddle : ¬ Read P selected.body updated := fun yes =>
    falseTarget ((Patch.readAt targetGraph).mpr ((Patch.readAt bodyGraph).mp yes))
  have falseSource : ¬ Read P sourceBody updated := fun yes =>
    falseMiddle
      (selected.descendant.2.2.2.2 value updated updated domain next next yes)
  exact ⟨value,updated,lookup,domain,next,falseSource,falseMiddle⟩

/-- The separately stored self law is handled at its head cutoff.
No larger raw instance formula is required to lie in the window. -/
theorem BoundedMinimal.ownSelfCounterOfAgreement
    (selected : BoundedMinimal P h i sourceBody sourceEnv)
    {Q : M → Prop}
    (agreement : ∀ c f, RankBoolean.Hull selected.degree c →
      (Read Q c f ↔ Read P c f))
    {j a f : M}
    (wf : WF a) (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f (atom 4 j a) selected.key)
    (failed : ¬ (Read Q (atom 4 j a) f → Read Q a f)) :
    ∃ value updated, Lookup f i value ∧ names h value ∧
      Next sourceEnv i value updated ∧
      ¬ Read P sourceBody updated ∧ ¬ Read P selected.body updated := by
  have binders := Patch.sameBinder selected.graph graph
  subst j
  obtain ⟨aliasDegree,aliasRank⟩ := KeyDegree.total (atom 4 i a)
  have same := Key.measureCoincide
    (RawTree.wfAllIntro i selected.descendant.1)
    selected.graph graph selected.descendant.2.2.1 aliasRank
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total a
  have member : RankSlice.Family selected.degree a := by
    have lower := KeyDegree.forallBody wf aliasRank bodyRank
    refine ⟨wf,bodyDegree,bodyRank,?_⟩
    rwa [← same] at lower
  have falseBody : ¬ Read P a f := fun yes =>
    failed (fun _ => (agreement a f (RankBoolean.base member)).mpr yes)
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup f i
  have domain : names h value := admitted i value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv i value
  have selfChange : Assignment.Change f i value f :=
    ⟨lookup,fun _ _ _ old => old⟩
  obtain ⟨scope,protectedKey,header,adds,rootBody⟩ := selected.graph.all
  have aliasHead : Key.Graph (num 0) f (atom 4 i a)
      (atom 4 (Key.boundKey i) protectedKey) := by
    rw [header] at graph
    exact graph
  obtain ⟨d,aliasScope,shape,aliasAdds,aliasBody⟩ := aliasHead.outputAll
  have bodies : a = d := (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst d
  have aligned := aliasBody.changeScope
    (fun n => (aliasAdds n).trans (adds n).symm)
  obtain ⟨leftKey,leftGraph⟩ := Key.total updated selected.body (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total f a (num 0)
  have equal := Key.release selected.descendant.1 adds next.1 selfChange
    rootBody aligned leftGraph rightGraph
  have falseMiddle : ¬ Read P selected.body updated := by
    intro yes
    apply falseBody
    apply (Patch.readAt rightGraph).mpr
    rw [← equal]
    exact (Patch.readAt leftGraph).mp yes
  have falseSource : ¬ Read P sourceBody updated := fun yes =>
    falseMiddle
      (selected.descendant.2.2.2.2 value updated updated domain next next yes)
  exact ⟨value,updated,lookup,domain,next,falseSource,falseMiddle⟩

private theorem pairLeft (z : M) {a b : M} (small : lt a b) :
    lt (pair a z) (pair b z) := by
  unfold pair
  exact mul_lt_mul_of_pos_right (pow_lt_pow_two small) (zero_lt_succ _)

private theorem pairRight (z : M) {a b : M} (small : lt a b) :
    lt (pair z a) (pair z b) := by
  unfold pair
  exact mul_lt_mul_of_pos_left
    (succ_lt_succ (mul_lt_mul_of_pos_left small zero_lt_two)) (two_pow_pos z)

theorem headSmall (i : M) {a b : M} (small : lt a b) :
    lt (atom 4 i a) (atom 4 i b) :=
  pairRight _ (pairRight _ (pairLeft (num 0) small))

/-- The selected root is strictly within the original source-pair
point. No selected environment bound has to be guessed afterwards. -/
theorem BoundedMinimal.pointSmall
    (selected : BoundedMinimal P h i sourceBody sourceEnv) :
    lt (pair (atom 4 i selected.body) sourceEnv)
      (pair (atom 4 i sourceBody) sourceEnv) :=
  pairLeft sourceEnv (headSmall i selected.below)

theorem BoundedMinimal.belowSource
    (selected : BoundedMinimal P h i (atom 3 a b) e)
    (predicate : Definable P)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (admitted : Assignment.Admissible (names h) e)
    (condition : Read P a e) (falseTarget : ¬ Read P (atom 4 i b) e)
    (rank : Degree (atom 4 i (atom 3 a b)) r) :
    lt selected.degree r := by
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i b)
  have candidate : Descendant P h i (atom 3 a b) e b e targetDegree :=
    ⟨wb,admitted,targetRank,falseTarget,reflexive.drop predicate wa fresh condition⟩
  exact lt_of_le_of_lt
    (selected.degreeLe (Choice.rightSmall 3 a b) candidate)
    (DistRank.targetBelow rank targetRank)

#print axioms rebind
#print axioms rightHead
#print axioms chooseBounded
#print axioms BoundedMinimal.ownDistribution
#print axioms BoundedMinimal.ownSelfCounterOfAgreement
#print axioms BoundedMinimal.pointSmall
#print axioms BoundedMinimal.belowSource
end LTF.RULES.RankTail.Conditional
