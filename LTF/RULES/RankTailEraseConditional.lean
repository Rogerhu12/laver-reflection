import LTF.RULES.RankTailEraseCounter
import LTF.RULES.RankBoolean

/-! Exact signed conditional forcing after deleting one source.
The four implications are actual internal raw formula codes.  Their
complete codes may exceed the parent degree; every Boolean leaf
nevertheless remains in the strict lower-degree hull. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s out c e degree body sourceEnv i x z : M}

theorem Erase.positiveTrue
    (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body e True) :
    TailForces out s degree (atom 3 c body) e True := by
  obtain ⟨a,left⟩ := RankSlice.clip out degree
  obtain ⟨d,right⟩ := RankSlice.clip s degree
  refine ⟨a,d,left,right,?_⟩
  intro table actual
  refine ⟨fun _ => True.intro,fun _ => ?_⟩
  apply (actual.1.imp (lt_succ_self _)).mpr
  intro yes
  have small : lt body (S (atom 3 c body)) :=
    lt_trans (Choice.rightSmall 3 c body) (lt_succ_self _)
  exact (erased.readPositive forced left right
    (actual.restrict (succ_le_of_lt small)) yes).mpr True.intro

theorem Erase.positiveFalse
    (erased : Erase p (pair c e) out)
    (forced : TailForces p s degree body e False) :
    TailForces out s degree (atom 3 c (negCode body)) e True := by
  obtain ⟨a,left⟩ := RankSlice.clip out degree
  obtain ⟨d,right⟩ := RankSlice.clip s degree
  refine ⟨a,d,left,right,?_⟩
  intro table actual
  refine ⟨fun _ => True.intro,fun _ => ?_⟩
  apply (actual.1.imp (lt_succ_self _)).mpr
  intro yes
  have targetSmall : lt (negCode body) (S (atom 3 c (negCode body))) :=
    lt_trans (Choice.rightSmall 3 c (negCode body)) (lt_succ_self _)
  apply (actual.1.neg targetSmall).mpr
  have small : lt body (S (atom 3 c (negCode body))) :=
    lt_trans (Choice.negSmall body) targetSmall
  exact (erased.readPositive forced left right
    (actual.restrict (succ_le_of_lt small)) yes).mp

theorem Erase.negativeTrue
    (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body e True) :
    TailForces p out degree (atom 3 (negCode c) body) e True := by
  obtain ⟨a,left⟩ := RankSlice.clip p degree
  obtain ⟨d,right⟩ := RankSlice.clip out degree
  refine ⟨a,d,left,right,?_⟩
  intro table actual
  refine ⟨fun _ => True.intro,fun _ => ?_⟩
  apply (actual.1.imp (lt_succ_self _)).mpr
  intro condition
  have guardSmall : lt (negCode c) (S (atom 3 (negCode c) body)) :=
    lt_trans (Choice.leftSmall 3 (negCode c) body) (lt_succ_self _)
  have no : ¬ bit table c := (actual.1.neg guardSmall).mp condition
  have small : lt body (S (atom 3 (negCode c) body)) :=
    lt_trans (Choice.rightSmall 3 (negCode c) body) (lt_succ_self _)
  exact (erased.readNegative forced left right
    (actual.restrict (succ_le_of_lt small)) no).mpr True.intro

theorem Erase.negativeFalse
    (erased : Erase s (pair c e) out)
    (forced : TailForces p s degree body e False) :
    TailForces p out degree (atom 3 (negCode c) (negCode body)) e True := by
  obtain ⟨a,left⟩ := RankSlice.clip p degree
  obtain ⟨d,right⟩ := RankSlice.clip out degree
  refine ⟨a,d,left,right,?_⟩
  intro table actual
  refine ⟨fun _ => True.intro,fun _ => ?_⟩
  apply (actual.1.imp (lt_succ_self _)).mpr
  intro condition
  have guardSmall : lt (negCode c) (S (atom 3 (negCode c) (negCode body))) :=
    lt_trans (Choice.leftSmall 3 (negCode c) (negCode body)) (lt_succ_self _)
  have no : ¬ bit table c := (actual.1.neg guardSmall).mp condition
  have targetSmall : lt (negCode body) (S (atom 3 (negCode c) (negCode body))) :=
    lt_trans (Choice.rightSmall 3 (negCode c) (negCode body)) (lt_succ_self _)
  apply (actual.1.neg targetSmall).mpr
  have small : lt body (S (atom 3 (negCode c) (negCode body))) :=
    lt_trans (Choice.negSmall body) targetSmall
  exact (erased.readNegative forced left right
    (actual.restrict (succ_le_of_lt small)) no).mp

theorem BrokenBody.lowerBody {u v : M}
    (broken : BrokenBody h b p s u v i body degree sourceEnv x z)
    (source : Mask h b p s) (included : Free.Includes u v p s) :
    RankSlice.Family degree body := by
  have parentMarked : mark p (atom 4 i body) sourceEnv ∨
      mark s (atom 4 i body) sourceEnv :=
    broken.2.2.elim (fun yes => .inl (included.1 _ _ yes.1))
      (fun no => .inr (included.2 _ _ no.1))
  have wf := NormImages.wfAll (source.formed parentMarked)
  obtain ⟨rank,graph⟩ := KeyDegree.total body
  exact ⟨wf,rank,graph,KeyDegree.forallBody wf broken.1 graph⟩

/-- The failed actual parent is replaced by its signed implication
under the erased child assumption.  These are new conditional
requirements, not assertions that the erased support is a Mask. -/
theorem BrokenBody.positiveCondition
    (source : Mask h b p s) (erased : Erase p (pair c e) out)
    (broken : BrokenBody h b p s out s i body degree sourceEnv x z)
    (needed : Needed degree body z c e) :
    (mark out (atom 4 i body) sourceEnv ∧
      TailForces out s degree (atom 3 c body) e True ∧
      RankBoolean.Hull degree (atom 3 c body)) ∨
    (mark s (atom 4 i body) sourceEnv ∧
      TailForces out s degree (atom 3 c (negCode body)) e True ∧
      RankBoolean.Hull degree (atom 3 c (negCode body))) := by
  have same : z = e := needed.1
  subst z
  have included : Free.Includes out s p s :=
    ⟨fun _ _ hit => erased.forget _ hit,fun _ _ hit => hit⟩
  have childHull := RankBoolean.base needed.2.2
  have bodyHull := RankBoolean.base (broken.lowerBody source included)
  rcases broken.2.2 with positive | negative
  · exact .inl ⟨positive.1,erased.positiveTrue positive.2.2.2.1,
      RankBoolean.imply childHull bodyHull⟩
  · exact .inr ⟨negative.1,erased.positiveFalse negative.2.2.2.1,
      RankBoolean.imply childHull (RankBoolean.negate bodyHull)⟩

theorem BrokenBody.negativeCondition
    (source : Mask h b p s) (erased : Erase s (pair c e) out)
    (broken : BrokenBody h b p s p out i body degree sourceEnv x z)
    (needed : Needed degree body z c e) :
    (mark p (atom 4 i body) sourceEnv ∧
      TailForces p out degree (atom 3 (negCode c) body) e True ∧
      RankBoolean.Hull degree (atom 3 (negCode c) body)) ∨
    (mark out (atom 4 i body) sourceEnv ∧
      TailForces p out degree (atom 3 (negCode c) (negCode body)) e True ∧
      RankBoolean.Hull degree (atom 3 (negCode c) (negCode body))) := by
  have same : z = e := needed.1
  subst z
  have included : Free.Includes p out p s :=
    ⟨fun _ _ hit => hit,fun _ _ hit => erased.forget _ hit⟩
  have childHull := RankBoolean.negate (RankBoolean.base needed.2.2)
  have bodyHull := RankBoolean.base (broken.lowerBody source included)
  rcases broken.2.2 with positive | negative
  · exact .inl ⟨positive.1,erased.negativeTrue positive.2.2.2.1,
      RankBoolean.imply childHull bodyHull⟩
  · exact .inr ⟨negative.1,erased.negativeFalse negative.2.2.2.1,
      RankBoolean.imply childHull (RankBoolean.negate bodyHull)⟩

#print axioms Erase.positiveTrue
#print axioms Erase.positiveFalse
#print axioms Erase.negativeTrue
#print axioms Erase.negativeFalse
#print axioms BrokenBody.positiveCondition
#print axioms BrokenBody.negativeCondition
end LTF.RULES.RankTail.MinimalMask
