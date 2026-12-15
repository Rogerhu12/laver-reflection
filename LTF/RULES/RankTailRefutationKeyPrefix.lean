import LTF.RULES.RankTailKeyPrefix
import LTF.RULES.RankTailRefutationQueries

/-! Restricting a later, larger key assignment preserves all seven
literal failure classes and the least failure in the original fixed
graph. Neither the graph bound nor its source codes are reselected. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s rows cut k columns q chosen old keyCut queryCut first second index graph : M}

theorem Failure.transferKeys
    (failure : Failure h p s rows cut k columns q chosen old first index)
    (same : Coded.KeyPrefix keyCut first second)
    (box : Queries rows cut k queryCut)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (priority : le columns keyCut) (chosenSmall : lt chosen keyCut) :
    Failure h p s rows cut k columns q chosen old second index := by
  have reading (c e : M) (point : lt (pair c e) queryCut) :
      Truncate.Read (Coded.Terminal first) c e ↔
        Truncate.Read (Coded.Terminal second) c e := by
    obtain ⟨key,origin⟩ := Key.total e c (num 0)
    exact same.read origin (keys c e key point origin)
  rcases failure with
    ⟨c,e,equal,point,typed,marked,denied⟩ |
    ⟨c,e,equal,point,typed,marked,yes⟩ |
    ⟨head,tail,env,equal,row,typed,yes,denied⟩ |
    ⟨a,b,equal,lower,small,degree,before,denied⟩ |
    ⟨a,b,equal,lower,small,degree,visible,denied,yes⟩ |
    ⟨b,equal,small,degree,before,denied⟩ |
    ⟨equal,denied⟩
  · exact .inl ⟨c,e,equal,point,typed,marked,
      fun yes => denied ((reading c e (lt_of_lt_of_le point box.1)).mpr yes)⟩
  · exact .inr (.inl ⟨c,e,equal,point,typed,marked,
      (reading c e (lt_of_lt_of_le point box.1)).mp yes⟩)
  · have headPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 head tail)) (box.2.2 _ _ _ row)
    have tailPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 head tail)) (box.2.2 _ _ _ row)
    exact .inr (.inr (.inl ⟨head,tail,env,equal,row,typed,
      (reading head env headPoint).mp yes,
      fun next => denied ((reading tail env tailPoint).mpr next)⟩))
  · exact .inr (.inr (.inr (.inl ⟨a,b,equal,lower,small,degree,before,
      fun yes => denied ((same b (lt_of_lt_of_le small priority)).mpr yes)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl
      ⟨a,b,equal,lower,small,degree,visible,denied,
        (same b (lt_of_lt_of_le small priority)).mp yes⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl
      ⟨b,equal,small,degree,before,
        fun yes => denied ((same b (lt_of_lt_of_le small priority)).mpr yes)⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr
      ⟨equal,fun yes => denied ((same chosen chosenSmall).mpr yes)⟩)))))

theorem First.transferKeys
    (firstFailure : First h p s rows cut k columns q chosen old first index)
    (same : Coded.KeyPrefix keyCut first second)
    (box : Queries rows cut k queryCut)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (priority : le columns keyCut) (chosenSmall : lt chosen keyCut) :
    First h p s rows cut k columns q chosen old second index := by
  refine ⟨firstFailure.1.transferKeys same box keys priority chosenSmall,?_⟩
  intro earlier smaller failure
  exact firstFailure.2 earlier smaller
    (failure.transferKeys same.symm box keys priority chosenSmall)

/-- Every later assignment, even beyond the fixed key bound, has
an actual original graph entry with the same least failed constraint.
The graph input is its genuine bounded bit restriction. -/
theorem Certificate.coversKeys
    (certificate : Certificate h p s rows cut k columns q chosen old keyCut graph)
    (box : Queries rows cut k queryCut)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (priority : le columns keyCut) (chosenSmall : lt chosen keyCut)
    (code : M) :
    ∃ small index,
      lt small (pow (num 2) keyCut) ∧
      Coded.KeyPrefix keyCut code small ∧
      bit graph (pair small index) ∧
      First h p s rows cut k columns q chosen old code index := by
  obtain ⟨small,bounded,matching⟩ := Coded.restrictKeys code keyCut
  obtain ⟨index,hit⟩ := certificate.total small bounded
  exact ⟨small,index,bounded,matching,hit,
    ((certificate.entry hit).2).transferKeys matching.symm box keys priority chosenSmall⟩

#print axioms Failure.transferKeys
#print axioms First.transferKeys
#print axioms Certificate.coversKeys
end LTF.RULES.RankTail.FiniteRefutation
