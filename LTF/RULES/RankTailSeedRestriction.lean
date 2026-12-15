import LTF.RULES.RankTailPrefixChoice
import LTF.RULES.RankTailResponseTruth

/-! Persistent seed strengthening keeps the same prefix maximum. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS strongerP strongerS cut t k columns levels : M}

theorem ResponsePrefixes.Family.forgetSeed
    (family : ResponsePrefixes.Family h r strongerP strongerS cut t)
    (included : Free.Includes seedP seedS strongerP strongerS) :
    ResponsePrefixes.Family h r seedP seedS cut t := by
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := family
  refine ⟨p,s,u,v,mask,?_,left,right,table⟩
  exact ⟨fun c e hit => keep.1 c e (included.1 c e hit),
    fun c e hit => keep.2 c e (included.2 c e hit)⟩

theorem AtomicResponses.Family.forgetSeed
    (family : AtomicResponses.Family h r strongerP strongerS cut t)
    (included : Free.Includes seedP seedS strongerP strongerS) :
    AtomicResponses.Family h r seedP seedS cut t :=
  ⟨ResponsePrefixes.Family.forgetSeed family.1 included,family.2⟩

theorem ResponsePrefixes.EventuallyTrue.strengthenSeed {c e : M}
    (response : ResponsePrefixes.EventuallyTrue h r seedP seedS k t c e)
    (included : Free.Includes seedP seedS strongerP strongerS) :
    ResponsePrefixes.EventuallyTrue h r strongerP strongerS k t c e := by
  obtain ⟨bound,ready⟩ := response
  exact ⟨bound,fun later fresh large family matching =>
    ready later fresh large
      (ResponsePrefixes.Family.forgetSeed family included) matching⟩

theorem ResponsePrefixes.Responds.strengthenSeed {i c e : M}
    (response : ResponsePrefixes.Responds h r seedP seedS k t i c e)
    (included : Free.Includes seedP seedS strongerP strongerS) :
    ResponsePrefixes.Responds h r strongerP strongerS k t i c e := by
  intro value updated domain next
  exact ResponsePrefixes.EventuallyTrue.strengthenSeed
    (response value updated domain next) included

theorem ResponsePrefixes.Best.strengthenSeed
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels t)
    (included : Free.Includes seedP seedS strongerP strongerS)
    (stable : ExtendibleTables.Extendible
      (AtomicResponses.Family h r strongerP strongerS) k t) :
    ResponsePrefixes.Best h r strongerP strongerS k columns levels t := by
  refine ⟨⟨best.1.1,stable⟩,?_⟩
  intro fresh candidate
  have original : ResponsePrefixes.Candidate h r seedP seedS k fresh :=
    ⟨candidate.1,candidate.2.map
      (fun _ _ family => AtomicResponses.Family.forgetSeed family included)⟩
  exact best.2 fresh original

#print axioms ResponsePrefixes.Family.forgetSeed
#print axioms AtomicResponses.Family.forgetSeed
#print axioms ResponsePrefixes.Responds.strengthenSeed
#print axioms ResponsePrefixes.Best.strengthenSeed
end LTF.RULES.RankTail
