import LTF.RULES.RankTailLowPinnedReading
import LTF.RULES.RankTailWindowFiniteCounter

/-! Construct and consume a finite counterrequest in the newly
selected low-pinned reading. The high part uses its restricted
maximum, while the boundary uses the original lower assignment.
Every step is an actual internal Horn edge, all negative endpoints
are the unchanged actual negative sources, and the value bound
does not depend on the eventual Mask's code. -/
namespace LTF.RULES.RankTail.FiniteExit
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h s plan top bound z rows ceiling bottom i originEnv body base syntaxCut : M}

/-- The existing finite test construction only needs the actual
counterrequest property. It does not require the candidate to be
an unrestricted maximum. -/
theorem testedOracle {seed n start r key : M}
    (alternative : ∀ root env key q, WF root → Degree root q →
      Key.Graph (num 0) env root key → Truncate.Universal key →
      lt q top → lt key bound → ¬ Coded.Terminal z key →
      Windows.Source h s plan top key ∨
        Coded.BadTail (Coded.Terminal z) h plan q key)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (records : ∀ body, bit base body ↔ lt body syntaxCut ∧
      Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv body)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (smallKey : lt key bound) (denied : ¬ Coded.Terminal z key)
    (smallBody : lt body syntaxCut) :
    InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body := by
  let R := fun body => ∀ r key, WF body →
    Degree (atom 4 i body) r → lt r top → le r ceiling →
    Key.Graph (num 0) originEnv (atom 4 i body) key →
    lt (pair (atom 4 i body) originEnv) bottom →
    lt key bound → ¬ Coded.Terminal z key → lt body syntaxCut →
    InternalHorn.Derived
      (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body
  have predicate := Coded.terminalDefined z
  have defined : Definable R := by
    unfold Definable R atom le
    repeat' first
      | apply app₁ (InternalHorn.derivedDefined
          (FiniteTests.ruleDefined predicate h rows i originEnv) base syntaxCut)
      | apply app₁ NormImages.wfDefined
      | apply app₂ KeyDegree.defined
      | apply app₄ Key.defGraph
      | apply app₁ predicate
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_eq
      | apply dp_or
      | apply dp_not
      | apply dp_imp
      | apply dp_all
  suffices R body from
    this r key formed rank lower rankRoom origin point smallKey denied smallBody
  apply strong_induction_on body defined
  intro body ih r key formed rank lower rankRoom origin point smallKey denied smallBody
  have atBase (endpoint : Endpoint (Coded.Terminal z)
      h s plan top rows ceiling bottom i originEnv body) :
      InternalHorn.Derived
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base syntaxCut body :=
    InternalHorn.fromSeed smallBody ((records body).mpr ⟨smallBody,endpoint⟩)
  rcases alternative (atom 4 i body) originEnv key r
      (RawTree.wfAllIntro i formed) rank origin
      (Truncate.universalKey origin) lower smallKey denied with negative | bad
  · exact atBase (.inr ⟨formed,r,key,rank,rankRoom,point,origin,negative⟩)
  have windowBelow (window : M) (lookup : Lookup plan r window) :
      le window bottom :=
    built.belowFirst (le_trans (le_of_lt lower) within) lookup first
  rcases bad with ⟨j,name,a,d,env,window,lookup,small,typed,wf,safe,sub,graph,no⟩ |
    ⟨j,a,b,env,window,lookup,small,typed,wa,wb,fresh,graph,condition,no⟩ |
    ⟨j,a,env,window,lookup,small,typed,wf,graph,no⟩
  · have binders := Patch.sameBinder origin graph
    subst j
    have codeSmall : lt (KeyTruth.instCode i a d) bottom :=
      lt_of_lt_of_le
        (lt_trans (fst_lt_pair (KeyTruth.instCode i a d) env) small)
        (windowBelow window lookup)
    have envSmall : lt env bottom :=
      lt_of_lt_of_le
        (lt_trans (snd_lt_pair (KeyTruth.instCode i a d) env) small)
        (windowBelow window lookup)
    have row : FiniteCut.At rows (atom 4 i a) d env :=
      (catalog (atom 4 i a) d env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i a) d) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i a) d) codeSmall,envSmall,
          .inl ⟨i,name,a,rfl,wf,safe,sub⟩⟩
    exact atBase (.inl ⟨formed,atom 4 i a,d,env,key,row,
      .inl ⟨i,name,a,rfl,wf,safe,sub⟩,typed,origin,graph,no⟩)
  · have binders := Patch.sameBinder origin graph
    subst j
    have aliasPoint : lt (pair (DistGeneral.code i a b) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have codeSmall : lt (DistGeneral.code i a b) bottom :=
      lt_trans (fst_lt_pair (DistGeneral.code i a b) env) aliasPoint
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (DistGeneral.code i a b) env) aliasPoint
    have row : FiniteCut.At rows (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) env :=
      (catalog (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) env).mpr
        ⟨lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,
          lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b))) codeSmall,envSmall,
          .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)⟩
    obtain ⟨left,child,targetKey,shape,rootTarget,aliasTarget⟩ :=
      Conditional.rightHead origin graph
    have children : WF left ∧ WF child :=
      DistFresh.wfImpChildren (shape ▸ formed)
    have shorter : lt child body := by
      rw [shape]
      exact Choice.rightSmall 3 left child
    obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i child)
    have rootRank : Degree (atom 4 i (atom 3 left child)) r := shape ▸ rank
    have lowerDegree : lt targetDegree r :=
      DistRank.targetBelow rootRank targetRank
    have targetPoint : lt (pair (atom 4 i b) env) bottom :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Choice.rightSmall 3 a (atom 4 i b)))
        (MultiArchiveMax.pointSmall
          (le_of_lt (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
            (atom 3 a (atom 4 i b)))) aliasPoint)
    have targetSmall : lt targetKey bound :=
      keys (atom 4 i b) env targetKey targetPoint aliasTarget
    have targetDenied : ¬ Coded.Terminal z targetKey :=
      fun yes => no ((Coded.readLeaf
        (z := z) ⟨i,b,.inr (.inr rfl)⟩ aliasTarget).mpr yes)
    have originalPoint : lt (pair (atom 4 i child) originEnv) bottom :=
      MultiArchiveMax.pointSmall (le_of_lt (Conditional.headSmall i shorter)) point
    have childTest := ih child shorter targetDegree targetKey children.2
      targetRank (lt_trans lowerDegree lower)
      (le_trans (le_of_lt lowerDegree) rankRoom) rootTarget originalPoint
      targetSmall targetDenied (lt_trans shorter smallBody)
    have edge : FiniteTests.Step (Coded.Terminal z) h rows i originEnv body child :=
      ⟨left,a,b,env,key,shape,children.1,children.2,row,
        wa,wb,fresh,typed,origin,graph,condition⟩
    exact InternalHorn.fire smallBody ⟨child,rfl,edge⟩ childTest childTest
  · have binders := Patch.sameBinder origin graph
    subst j
    have aliasPoint : lt (pair (atom 4 i a) env) bottom :=
      lt_of_lt_of_le small (windowBelow window lookup)
    have headSmall : lt (atom 4 i a) bottom :=
      lt_trans (fst_lt_pair (atom 4 i a) env) aliasPoint
    have envSmall : lt env bottom :=
      lt_trans (snd_lt_pair (atom 4 i a) env) aliasPoint
    have row : FiniteCut.At rows (atom 4 i a) a env :=
      (catalog (atom 4 i a) a env).mpr
        ⟨headSmall,lt_trans (Choice.rightSmall 4 i a) headSmall,envSmall,
          .inr (.inr ⟨i,a,rfl,rfl,wf⟩)⟩
    exact atBase (.inl ⟨formed,atom 4 i a,a,env,key,row,
      .inr ⟨i,a,rfl,rfl,wf⟩,typed,origin,graph,no⟩)


theorem fromOracle {seed n start r key : M}
    (alternative : ∀ root env key q, WF root → Degree root q →
      Key.Graph (num 0) env root key → Truncate.Universal key →
      lt q top → lt key bound → ¬ Coded.Terminal z key →
      Windows.Source h s plan top key ∨
        Coded.BadTail (Coded.Terminal z) h plan q key)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (first : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (formed : WF body) (rank : Degree (atom 4 i body) r)
    (lower : lt r top) (rankRoom : le r ceiling)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Patch.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    ∃ base tests,
      (∀ a, bit base a ↔ lt a (S body) ∧
        Endpoint (Coded.Terminal z) h s plan top rows ceiling bottom i originEnv a) ∧
      (∀ a, bit tests a ↔ InternalHorn.Derived
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base (S body) a) ∧
      InternalHorn.Closed
        (FiniteTests.Rule (Coded.Terminal z) h rows i originEnv) base (S body) tests ∧
      bit tests body := by
  obtain ⟨base,tests,records,derived,closed⟩ :=
    compile (Coded.terminalDefined z) h s plan top rows ceiling bottom i originEnv (S body)
  have no : ¬ Coded.Terminal z key :=
    fun yes => denied ((Coded.readLeaf
      (z := z) ⟨i,body,.inr (.inr rfl)⟩ origin).mpr yes)
  exact ⟨base,tests,records,derived,closed,(derived body).mpr
    (testedOracle alternative built within first keys catalog records formed rank lower
      rankRoom origin point (keys _ _ _ point origin) no (lt_succ_self body))⟩

#print axioms testedOracle
#print axioms fromOracle
end LTF.RULES.RankTail.FiniteExit

namespace LTF.RULES.RankTail.LowPinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s plan top bound floor initial oldZ z chosen selectedRoot selectedEnv : M}
variable {seed n start bottom rows nodes points challenge i body originEnv q key : M}

/-- The new candidate is supplied by chooseWindow, not by an
additional consistency assumption. This consumes every finite
test in that same reading and actual Mask, including unrestricted
mixed bodies whose target degree lies above the original raise. -/
theorem counter
    (best : Best h p s plan top bound floor initial z)
    (original : Coded.Best h p s plan top bound oldZ)
    (matching : ∀ key, Coded.Terminal initial key ↔
      WindowPatch.Terminal (Coded.Terminal oldZ) h p plan top floor chosen key)
    (selectedWF : WF selectedRoot) (selectedRank : Degree selectedRoot floor)
    (selectedGraph : Key.Graph (num 0) selectedEnv selectedRoot chosen)
    (first : LocalObstruction.Window.First (Coded.Terminal z) h plan top)
    (source : Mask h challenge p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (keys : ∀ c e key, lt (pair c e) bottom →
      Key.Graph (num 0) e c key → lt key bound)
    (catalog : FiniteCut.Catalogue bottom rows)
    (budget : BoundedResponses.Budget bottom rows nodes points)
    (formed : WF body) (rank : Degree (atom 4 i body) q)
    (lower : lt q first.degree)
    (origin : Key.Graph (num 0) originEnv (atom 4 i body) key)
    (point : lt (pair (atom 4 i body) originEnv) bottom)
    (denied : ¬ Patch.Read (Coded.Terminal z) (atom 4 i body) originEnv) :
    FiniteTests.Counter (Coded.Terminal z) h
      (prefixWitnessLimit nodes) i originEnv body := by
  have alternative : ∀ root env key r, WF root → Degree root r →
      Key.Graph (num 0) env root key → Truncate.Universal key →
      lt r top → lt key bound → ¬ Coded.Terminal z key →
      Windows.Source h s plan top key ∨
        Coded.BadTail (Coded.Terminal z) h plan r key := by
    intro root env key r wf atRank graph universal below small no
    exact best.falseAlternative original matching selectedWF selectedRank selectedGraph
      wf atRank graph universal below small no
  obtain ⟨base,tests,records,derived,closed,hit⟩ :=
    FiniteExit.fromOracle (ceiling := q) alternative built within atBottom keys catalog
      formed rank (lt_trans lower first.below) (le_refl q) origin point denied
  exact FiniteExit.counterBeforeFirst first best.member source built within
    atBottom budget lower
    (fun a small present => ((records a).mp present).2) ((derived body).mp hit)

#print axioms counter
end LTF.RULES.RankTail.LowPinned
