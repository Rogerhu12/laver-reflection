import LTF.RULES.RankTailQuantifierFreeWindowSource
import LTF.RULES.RankTailQuantifierFreeBatch
import LTF.RULES.RankTailCodedChoice

/-! Collect every genuinely true quantifier-free-body universal
before taking the actual mask and original coded maximum. The
subsequent window patch retains those real source marks. This
handles QF targets above as well as below the raised degree. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {h top cut p s u v : M}

def TrueCover (h top cut p : M) :=
  ∀ c e, lt (pair c e) cut → TrueUniversal h top c e → mark p c e

theorem TruePrefix.covers (records : TruePrefix h top cut p) :
    TrueCover h top cut p :=
  fun c e small yes => (records c e).mpr ⟨small,yes⟩

theorem TrueCover.mono (covers : TrueCover h top cut p)
    (keep : Free.Includes p s u v) : TrueCover h top cut u :=
  fun c e small yes => keep.1 c e (covers c e small yes)

/-- The truth seed, its real persistent merge, the actual response,
and the original finite maximum are all constructed. The lower
joint hypotheses are the same ones used by prepareBest. -/
theorem prepareCandidate
    {seedP seedS plan n start seed bottom : M}
    (source : RankedLive h top seedP seedS)
    (lowerJoint : ∀ q, lt q top → Joint h q)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom)
    (requested : M) :
    ∃ bound challenge p s z, le requested challenge ∧
      Mask h challenge p s ∧ RankPersistent.Closed top p s ∧
      Free.Includes seedP seedS p s ∧ TrueCover h top bottom p ∧
      Coded.Best h p s plan top bound z ∧
      ∀ c e key, lt (pair c e) bottom →
        Key.Graph (num 0) e c key → lt key bound := by
  obtain ⟨truth,_,records⟩ := collectTrue h top bottom
  obtain ⟨baseP,baseS,persistent,old,new⟩ := source.merge records.ranked
  obtain ⟨bound,challenge,large,keys,ready⟩ :=
    Coded.prepareBest lowerJoint built within atBottom requested
  obtain ⟨p,s,mask,keep,closed⟩ := persistent challenge
  obtain ⟨z,best⟩ := ready p s mask closed
  have retained : Free.Includes seedP seedS p s :=
    ⟨fun c e hit => keep.1 c e (old.1 c e hit),
      fun c e hit => keep.2 c e (old.2 c e hit)⟩
  have covers : TrueCover h top bottom p :=
    (records.covers.mono new).mono keep
  exact ⟨bound,challenge,p,s,z,large,mask,closed,retained,covers,best,keys⟩

#print axioms prepareCandidate
end LTF.RULES.RankTail.QuantifierFree

namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {p s plan top bound z raised chosen b : M}

/-- The true target is already a literal mark of the same actual
response mask, because its finite truth diagram was installed
before that response and the maximum. No new response family or
arbitrary history extension is used. -/
theorem First.quantifierFreeTargetOfCoverAtZero
    {seed n start bottom i a d key : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (candidate : Coded.Candidate (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (covers : QuantifierFree.TrueCover (num 0) top bottom p)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (quantifierFree : QuantifierFree.Form d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env) :
    Truncate.Read (edited (num 0) p plan top raised chosen z)
      (atom 4 i d) first.env := by
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) (num 0) p plan top raised chosen
  have values : QuantifierFree.AllValues (num 0) i d first.env := by
    intro value updated domain next
    have yes := first.quantifierFreeResponseAtZero candidate source built within
      atBottom large selected safe wa quantifierFree fresh rank rowPoint head positive
      condition domain next
    exact (QuantifierFree.readingValue predicate
      (WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z updated))
      (QuantifierFree.windowMembership selected) quantifierFree).mp yes
  obtain ⟨degree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  have smaller : lt degree first.degree := DistRank.targetBelow rank targetRank
  have beforeTop : lt degree top := lt_trans smaller first.below
  have formed : WF (atom 4 i d) := RawTree.wfAllIntro i (QuantifierFree.formed quantifierFree)
  have tiny : lt (atom 4 i d) (DistGeneral.code i a d) :=
    lt_trans (Choice.rightSmall 3 a (atom 4 i d))
      (Choice.rightSmall 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d)))
  have atMajor : lt (pair (atom 4 i d) first.env) first.window :=
    MultiArchiveMax.pointSmall (.inl tiny) rowPoint
  have majorWithin : le first.degree n := le_trans (.inl first.below) within
  have atBottomPoint : lt (pair (atom 4 i d) first.env) bottom :=
    lt_of_lt_of_le atMajor (built.belowFirst majorWithin first.atWindow atBottom)
  have trueTarget : QuantifierFree.TrueUniversal (num 0) top (atom 4 i d) first.env :=
    ⟨⟨formed,degree,targetRank,beforeTop⟩,i,d,rfl,quantifierFree,values⟩
  have marked := covers _ _ atBottomPoint trueTarget
  obtain ⟨window,atWindow⟩ := Diagonal.existsLookup plan degree
  have point : lt (pair (atom 4 i d) first.env) window :=
    lt_of_lt_of_le atMajor
      (built.monotone (.inl smaller) majorWithin first.atWindow atWindow)
  obtain ⟨targetKey,targetGraph⟩ := Key.total first.env (atom 4 i d) (num 0)
  have origin := Windows.sourceAt marked formed first.admitted targetRank beforeTop
    atWindow point targetGraph
  have leaf : Free.Leaf (atom 4 i d) := ⟨i,d,.inr (.inr rfl)⟩
  have previous := candidate.sourcePositive leaf targetGraph origin
  exact WindowPatch.sourceKept (Coded.terminalDefined z) leaf targetGraph origin previous

#print axioms First.quantifierFreeTargetOfCoverAtZero
end LTF.RULES.RankTail.LocalObstruction.Window
