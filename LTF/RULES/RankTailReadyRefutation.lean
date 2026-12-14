import LTF.RULES.RankTailReadyPriority
import LTF.RULES.RankTailPinnedFirstCut

/-! A prepared priority supplies an actual pinned refutation and
a genuine higher positive source from the original prefix maximum. -/
namespace LTF.RULES.RankTail.ReadyPriority
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open FiniteRefutation
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old columns levels : M}

theorem Minimum.firstRefutation (selected : Minimum h r seedP seedS k old)
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (levelRoom : lt r levels)
    (keyRoom : ∀ c e key, lt (pair c e) k →
      Key.Graph (num 0) e c key → lt key columns)
    (requestedWindow : M) :
    ∃ goalCut rows queryCut keyCut graph a d,
      FiniteRefutation.Queries rows goalCut k queryCut ∧
      le selected.conditionCut queryCut ∧ le requestedWindow queryCut ∧
      FiniteCut.Catalogue goalCut rows ∧ le columns keyCut ∧
      (∀ c e key, lt (pair c e) queryCut →
        Key.Graph (num 0) e c key → lt key keyCut) ∧
      RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns selected.degree selected.key
        old keyCut graph ∧
      (∀ requested, ∃ table,
        Pinned.Family h r seedP seedS k old selected.conditionCut selected.condition
          rows goalCut columns selected.degree selected.key keyCut queryCut
          graph a d requested table) ∧
      ∃ i body env rank,
        WF body ∧ Assignment.Admissible (names h) env ∧
        Used 0 graph (atom 4 i body) env ∧
        Degree (atom 4 i body) rank ∧ lt selected.degree rank ∧ lt rank r := by
  obtain ⟨lower,small,atDegree,denied,visible⟩ :=
    selected.eligible best levelRoom keyRoom
  obtain ⟨goalCut,rows,queryCut,keyCut,graph,a,d,box,conditionRoom,windowRoom,
    catalog,priorityRoom,keys,_,_,_,ranked,certificate,every,_⟩ :=
    Pinned.prepared best lower small atDegree denied visible
      selected.responses requestedWindow
  obtain ⟨c,e,i,body,rank,point,typed,marked,used,shape,atRank,higher,upper⟩ :=
    Pinned.firstCut every box catalog keys selected.above selected.matching box.1
      (RawTree.wfAllIntro selected.binder selected.formed) selected.rank
      selected.graph atDegree.1 (lt_of_lt_of_le small priorityRoom)
  subst c
  have bodyWF : WF body := NormImages.wfAll (ranked.live.formed (.inl marked))
  exact ⟨goalCut,rows,queryCut,keyCut,graph,a,d,box,conditionRoom,windowRoom,
    catalog,priorityRoom,keys,ranked,certificate,every,
    i,body,e,rank,bodyWF,typed,used,atRank,higher,upper⟩

theorem Minimum.strictlyBelow (selected : Minimum h r seedP seedS k old)
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (levelRoom : lt r levels)
    (keyRoom : ∀ c e key, lt (pair c e) k →
      Key.Graph (num 0) e c key → lt key columns) :
    lt selected.degree r := by
  obtain ⟨goalCut,rows,queryCut,keyCut,graph,a,d,_,_,_,_,_,_,_,_,_,
    i,body,env,rank,_,_,_,_,higher,upper⟩ :=
    selected.firstRefutation best levelRoom keyRoom (num 0)
  exact lt_trans higher upper

#print axioms Minimum.firstRefutation
#print axioms Minimum.strictlyBelow
end LTF.RULES.RankTail.ReadyPriority
