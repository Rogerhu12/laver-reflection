import LTF.RULES.RankTailMarkedDist
import LTF.RULES.RankTailFiniteResponses

/-! The actual negative-target branch of a distribution cut.
Both source parents and all three updates are consumed in one table.
No merely false bit is interpreted as a negative marker. -/
namespace LTF.RULES.RankTail.FiniteMarked
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r q b p s u v cut bound t i body sourceEnv chosen : M}

theorem TailForces.onHigher {a e : M} {P : Prop}
    (forced : _root_.LTF.RULES.RankTail.TailForces p s q a e P) (small : le q r)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v) :
    LocalForces u v a e P := by
  obtain ⟨yes,no,positive,negative,force⟩ := forced
  apply force.mono
  constructor
  · intro c f hit
    exact left.keeps ((positive.member hit).mono small) (positive.forget hit)
  · intro c f hit
    exact right.keeps ((negative.member hit).mono small) (negative.forget hit)

private theorem recordBounds {head tail env : M}
    (small : lt (pair head (pair tail env)) cut) :
    lt (pair head env) (pair cut cut) ∧ lt (pair tail env) cut := by
  have first : lt head cut := lt_trans (fst_lt_pair head (pair tail env)) small
  have rest : lt (pair tail env) cut :=
    lt_trans (snd_lt_pair head (pair tail env)) small
  have last : lt env cut := lt_trans (snd_lt_pair tail env) rest
  exact ⟨pair_lt_pair first last,rest⟩

theorem excludesCondition
    {j k a d env negativeBody negativeEnv targetKey : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) b)
    (source : Mask h b p s)
    (positive : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admittedSource : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wa : WF a) (wd : WF d) (fresh : Absent j a)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 j (atom 3 a d))
      (pair (atom 3 a (atom 4 j d)) env)) cut)
    (alias : Key.Graph (num 0) env (atom 4 j (atom 3 a d)) chosen)
    (negative : mark s (atom 4 k negativeBody) negativeEnv)
    (negativeAdmitted : Assignment.Admissible (names h) negativeEnv)
    (negativeSmall : lt (pair (atom 4 k negativeBody) negativeEnv) cut)
    (target : Key.Graph (num 0) env (atom 4 j d) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv
      (atom 4 k negativeBody) targetKey) :
    ¬ mark t a env := by

  have firstBinder := Patch.sameBinder root alias
  subst j
  have secondBinder := Patch.sameBinder target negativeGraph
  subst k
  have formed : WF body := NormImages.wfAll (source.formed (.inl positive))
  have negativeWF : WF negativeBody := NormImages.wfAll (source.formed (.inr negative))
  obtain ⟨majorDegree,majorRank⟩ := KeyDegree.total (atom 4 i (atom 3 a d))
  have majorEqual := Key.measureCoincide (RawTree.wfAllIntro i formed)
    root alias rank majorRank
  obtain ⟨targetDegree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  obtain ⟨negativeDegree,negativeRank⟩ := KeyDegree.total (atom 4 i negativeBody)
  have negativeEqual := Key.measureCoincide (RawTree.wfAllIntro i wd)
    target negativeGraph targetRank negativeRank
  have below : lt negativeDegree r := by
    have small := DistRank.targetBelow majorRank targetRank
    rwa [← majorEqual,negativeEqual] at small
  obtain ⟨value,domain,selected,negativeUpdate,negativeNext,negativeForce⟩ :=
    ((source (atom 4 i negativeBody) negativeEnv (.inr negative)).2.2.2
      i negativeBody negativeDegree rfl negativeRank).2 negative
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists sourceEnv i value
  obtain ⟨aliasUpdate,aliasNext⟩ := Choice.nextExists env i value
  have sourceBound : lt (pair (atom 4 i body) sourceEnv) (pair cut cut) :=
    lt_trans smallSource (fst_lt_pair cut cut)
  have negativeBound : lt (pair (atom 4 i negativeBody) negativeEnv) (pair cut cut) :=
    lt_trans negativeSmall (fst_lt_pair cut cut)
  have rowPoints := recordBounds smallRow
  have sourceLimits := box i body negativeBody sourceEnv negativeEnv
    sourceBound negativeBound value selected sourceUpdate negativeUpdate sourceNext negativeNext
  have aliasLimits := box i (atom 3 a d) negativeBody env negativeEnv
    rowPoints.1 negativeBound value selected aliasUpdate negativeUpdate aliasNext negativeNext
  have trueSource := FiniteResponses.parentResponse source positive rank admittedSource domain
    (.inl (lt_of_lt_of_le sourceLimits.1 large)) sourceNext left right table sourceLimits.2.1
  have noNegative : ¬ mark t negativeBody negativeUpdate := fun yes =>
    (table.forces (Assignment.preserves negativeAdmitted domain negativeNext.1)
      sourceLimits.2.2
      (TailForces.onHigher negativeForce (.inl below) left right)).mp yes
  have sourceTyped := Assignment.preserves admittedSource domain sourceNext.1
  have aliasTyped := Assignment.preserves admitted domain aliasNext.1
  have negativeTyped := Assignment.preserves negativeAdmitted domain negativeNext.1
  obtain ⟨bodyKey,sourceBodyGraph,aliasBodyGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads formed root alias sourceNext aliasNext
  have trueImplication : mark t (atom 3 a d) aliasUpdate :=
    (table.2 body sourceUpdate (atom 3 a d) aliasUpdate bodyKey
      sourceLimits.2.1 aliasLimits.2.1 formed (RawTree.wfImpIntro wa wd)
      sourceTyped aliasTyped sourceBodyGraph aliasBodyGraph).mp trueSource
  obtain ⟨counterKey,targetBodyGraph,negativeBodyGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wd target negativeGraph aliasNext negativeNext
  have targetPoint : lt (pair d aliasUpdate) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 a d)) aliasLimits.2.1
  have noTarget : ¬ mark t d aliasUpdate := fun yes =>
    noNegative ((table.2 d aliasUpdate negativeBody negativeUpdate counterKey
      targetPoint sourceLimits.2.2 wd negativeWF aliasTyped negativeTyped
      targetBodyGraph negativeBodyGraph).mp yes)

  have noConditionAtUpdate : ¬ mark t a aliasUpdate := by
    intro yes
    obtain ⟨row,good,matching⟩ :=
      table.1 (atom 3 a d) aliasUpdate aliasTyped aliasLimits.2.1
    have leftSmall : lt a (S (atom 3 a d)) :=
      lt_trans (Choice.leftSmall 3 a d) (lt_succ_self _)
    have rightSmall : lt d (S (atom 3 a d)) :=
      lt_trans (Choice.rightSmall 3 a d) (lt_succ_self _)
    have body := (good.1.imp (lt_succ_self (atom 3 a d))).mp
      ((matching (atom 3 a d) (lt_succ_self _)).mpr trueImplication)
      ((matching a leftSmall).mpr yes)
    exact noTarget ((matching d rightSmall).mp body)
  have tailPoint : lt (pair (atom 3 a (atom 4 i d)) env) bound :=
    lt_of_lt_of_le rowPoints.2 room
  have oldConditionPoint : lt (pair a env) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a (atom 4 i d))) tailPoint
  have newConditionPoint : lt (pair a aliasUpdate) bound :=
    MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a d)) aliasLimits.2.1
  obtain ⟨conditionKey,conditionGraph⟩ := Key.total env a (num 0)
  obtain ⟨changedKey,changedGraph⟩ := Key.total aliasUpdate a (num 0)
  have sameCondition := Key.absentChange wa fresh aliasNext.1 conditionGraph changedGraph
  have noCondition : ¬ mark t a env := fun yes =>
    noConditionAtUpdate
      ((table.2 a env a aliasUpdate conditionKey
        oldConditionPoint newConditionPoint wa wa admitted aliasTyped
        conditionGraph (sameCondition.symm ▸ changedGraph)).mp yes)
  exact noCondition

theorem distributionTail
    {j k a d env negativeBody negativeEnv targetKey : M}
    (box : Windows.Box (pair cut cut) bound) (room : le cut bound)
    (large : le (prefixWitnessLimit (pair cut cut)) b)
    (source : Mask h b p s)
    (positive : mark p (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (admittedSource : Assignment.Admissible (names h) sourceEnv)
    (smallSource : lt (pair (atom 4 i body) sourceEnv) cut)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (table : GlobalFiniteTable h u v bound t)
    (wa : WF a) (wd : WF d) (fresh : Absent j a)
    (admitted : Assignment.Admissible (names h) env)
    (smallRow : lt (pair (atom 4 j (atom 3 a d))
      (pair (atom 3 a (atom 4 j d)) env)) cut)
    (alias : Key.Graph (num 0) env (atom 4 j (atom 3 a d)) chosen)
    (negative : mark s (atom 4 k negativeBody) negativeEnv)
    (negativeAdmitted : Assignment.Admissible (names h) negativeEnv)
    (negativeSmall : lt (pair (atom 4 k negativeBody) negativeEnv) cut)
    (target : Key.Graph (num 0) env (atom 4 j d) targetKey)
    (negativeGraph : Key.Graph (num 0) negativeEnv
      (atom 4 k negativeBody) targetKey) :
    mark t (atom 3 a (atom 4 j d)) env := by
  have denied := excludesCondition box room large source positive rank
    admittedSource smallSource root left right table wa wd fresh admitted
    smallRow alias negative negativeAdmitted negativeSmall target negativeGraph
  have tailPoint : lt (pair (atom 3 a (atom 4 j d)) env) bound :=
    lt_of_lt_of_le (recordBounds smallRow).2 room
  obtain ⟨row,good,matching⟩ :=
    table.1 (atom 3 a (atom 4 j d)) env admitted tailPoint
  have leftSmall : lt a (S (atom 3 a (atom 4 j d))) :=
    lt_trans (Choice.leftSmall 3 a (atom 4 j d)) (lt_succ_self _)
  have goal := (good.1.imp (lt_succ_self (atom 3 a (atom 4 j d)))).mpr
    (fun yes => (denied ((matching a leftSmall).mp yes)).elim)
  exact (matching (atom 3 a (atom 4 j d)) (lt_succ_self _)).mp goal

/-- The same prepared table can be passed both to directTail and to
distributionTail for every applicable record in the fixed prefix. -/
theorem prepare {top : M}
    (lowerJoint : ∀ q, lt q top → Joint h q) (cut requested : M) :
    ∃ bound b, le cut bound ∧ le requested b ∧
      Windows.Box (pair cut cut) bound ∧
      le (prefixWitnessLimit (pair cut cut)) b ∧
      ∀ r, lt r top → ∀ p s u v, Mask h b p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        ∃ t, GlobalFiniteTable h u v bound t := by
  obtain ⟨bound,room,box⟩ := FiniteResponses.responseBox cut
  obtain ⟨b,enough,ready⟩ := Windows.uniformBound lowerJoint bound
    (add requested (prefixWitnessLimit (pair cut cut)))
  refine ⟨bound,b,room,
    le_trans (le_add_right requested (prefixWitnessLimit (pair cut cut))) enough,
    box,le_trans (le_add_left requested (prefixWitnessLimit (pair cut cut))) enough,?_⟩
  intro r smaller p s u v source left right
  exact ready r smaller u v (source.clip left right) (RankPersistent.closed left right)

#print axioms excludesCondition
#print axioms distributionTail
#print axioms prepare
end LTF.RULES.RankTail.FiniteMarked
