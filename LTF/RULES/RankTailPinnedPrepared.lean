import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailRefutationQueries
import LTF.RULES.RankTailRefutationCompletion

/-! Construct the pinned response family from actual blocked
improvement, retaining both the observation and condition prefixes. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open ResponsePrefixes (Valued Visible)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base columns levels q chosen : M}

theorem prepared
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen)
    (responses : OwnResponses.Cofinal h r seedP seedS l base chosen)
    (requestedWindow : M) :
    ∃ goalCut rows queryCut keyCut graph a d,
      Queries rows goalCut k queryCut ∧
      le l queryCut ∧ le requestedWindow queryCut ∧
      FiniteCut.Catalogue goalCut rows ∧ le columns keyCut ∧
      (∀ c e key, lt (pair c e) queryCut →
        Key.Graph (num 0) e c key → lt key keyCut) ∧
      lt graph (graphBound goalCut rows columns q keyCut) ∧
      lt a (pow (num 2) queryCut) ∧ lt d (pow (num 2) queryCut) ∧
      RankedLive h r a d ∧
      Certificate h a d rows goalCut k columns q chosen old keyCut graph ∧
      (∀ requested, ∃ table,
        Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut queryCut graph a d requested table) ∧
      ExtendibleTables.Extendible
        (Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut queryCut graph a d) l base := by
  have bigger : le r (add r (S q)) := le_add_right r (S q)
  have inside : lt q (add r (S q)) :=
    lt_of_lt_of_le (lt_succ_self q) (le_add_left r (S q))
  obtain ⟨bound,reject⟩ :=
    blocked best lower small atDegree denied visible bigger inside
  obtain ⟨rows,catalog⟩ := FiniteCut.catalogue bound
  obtain ⟨queryCut,largeBox⟩ := queries rows bound (add k (add l requestedWindow))
  have box : Queries rows bound k queryCut :=
    ⟨largeBox.1,
      le_trans (le_add_right k (add l requestedWindow)) largeBox.2.1,
      largeBox.2.2⟩
  have conditionRoom : le l queryCut :=
    le_trans (le_trans (le_add_right l requestedWindow)
      (le_add_left k (add l requestedWindow))) largeBox.2.1
  have requestedRoom : le requestedWindow queryCut :=
    le_trans (le_trans (le_add_left l requestedWindow)
      (le_add_left k (add l requestedWindow))) largeBox.2.1
  obtain ⟨rawBound,rawKeys⟩ := Key.pointBound queryCut
  let keyCut := add columns rawBound
  have keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut :=
    fun c e key point graph =>
      lt_of_lt_of_le (rawKeys c e key point graph) (le_add_left columns rawBound)
  have certificates : ∀ later p s u v : M,
      le bound later → Mask h later p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      ∃ graph, Certificate h u v rows bound k columns q chosen old keyCut graph := by
    intro later p s u v enough source keep left right
    exact build keyCut (fun z _ =>
      reject bound (le_refl bound) rows catalog later p s u v
        source enough keep left right z)
  obtain ⟨graph,a,d,smallGraph,smallA,smallD,live,certificate,every,stable⟩ :=
    complete responses certificates box.1
  exact ⟨bound,rows,queryCut,keyCut,graph,a,d,box,conditionRoom,requestedRoom,
    catalog,le_add_right columns rawBound,keys,smallGraph,smallA,smallD,
    live,certificate,every,stable⟩

#print axioms prepared
end LTF.RULES.RankTail.FiniteRefutation.Pinned
