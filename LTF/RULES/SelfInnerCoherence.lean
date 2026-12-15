import LTF.RULES.SelfInnerCompletion
import LTF.RULES.SelfInnerPersistent

/-! Consistency is proved by source-code induction at admissible
assignments. A shared universal mark is compared at one actual least
update, and that update remains admissible. No separation assumption
is added to the semantics. -/
namespace LTF.RULES.SelfInner
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s c e a : M}

theorem exclude (admitted : Assignment.Admissible (names h) e)
    (yes : Positive (names h) (chart selector) c e)
    (no : Negative (names h) (chart selector) c e) : False := by
  let R := fun c => ∀ e, Assignment.Admissible (names h) e →
    ¬ (Positive (names h) (chart selector) c e ∧
      Negative (names h) (chart selector) c e)
  have dp : Definable R := by
    unfold Definable R
    repeat' first
      | apply admittedDef
      | apply positiveDef selector
      | apply negativeDef selector
      | apply dt_var
      | apply dt_const
      | apply dp_not
      | apply dp_and
      | apply dp_imp
      | apply dp_all
  suffices done : R c from done e admitted ⟨yes,no⟩
  apply strong_induction_on c dp
  intro c ih e admitted signed
  obtain ⟨p,s,positive,good⟩ := positiveIff.mp signed.1
  obtain ⟨u,v,negative,bad⟩ := negativeIff.mp signed.2
  obtain ⟨r,t,live,left,right⟩ := positive.merge negative
  obtain ⟨r',t',large,keep,closed⟩ := selfSaturated live admitted (S c)
  obtain ⟨p',s',mask,included⟩ := large (num 0)
  have separate : ∀ q, lt q (S c) → mark r' q e → ¬ mark t' q e := by
    intro q small pos neg
    obtain ⟨i,y,kind⟩ := large.leaf (.inl pos)
    rcases kind with rfl | rfl | rfl
    · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
      obtain ⟨z,hz⟩ := Diagonal.existsLookup e y
      have law := (((mask _ e (.inl (included.1 _ e pos))).2.1
        i y x z hx hz).1 rfl)
      exact law.2 (included.2 _ e neg) (law.1 (included.1 _ e pos))
    · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
      obtain ⟨z,hz⟩ := Diagonal.existsLookup e y
      have law := (((mask _ e (.inl (included.1 _ e pos))).2.1
        i y x z hx hz).2 rfl)
      exact law.2 (included.2 _ e neg) (law.1 (included.1 _ e pos))
    · obtain ⟨x,domain,_,z,next,negativeBody⟩ := large.counter neg
      have positiveBody := large.instantiateMark pos domain next
      have validUpdate := Assignment.preserves admitted domain next.1
      exact ih y (lt_of_lt_of_le (Choice.rightSmall 4 i y) (lt_succ.mp small))
        z validUpdate ⟨positiveBody,negativeBody⟩
  obtain ⟨z,table⟩ := completeWith large closed separate
  exact (((bad.mono right).mono keep) z table).mp
    ((((good.mono left).mono keep) z table).mpr trivial)

theorem Live.separate (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e)
    (yes : mark p c e) (no : mark s c e) : False :=
  exclude admitted (live.positive (byPositive yes)) (live.negative (byNegative no))

theorem Live.complete (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, Compatible p s cut e t := by
  obtain ⟨u,v,large,keep,closed⟩ := selfSaturated live admitted cut
  obtain ⟨t,table⟩ := completeWith large closed
    (fun _ _ yes no => large.separate admitted yes no)
  exact ⟨t,table.pull keep⟩

theorem modusPonens (admitted : Assignment.Admissible (names h) e)
    (major : Positive (names h) (chart selector) (atom 3 a c) e)
    (minor : Positive (names h) (chart selector) a e) :
    Positive (names h) (chart selector) c e := by
  obtain ⟨p,s,majorLive,majorForce⟩ := positiveIff.mp major
  obtain ⟨u,v,minorLive,minorForce⟩ := positiveIff.mp minor
  obtain ⟨r,t,live,left,right⟩ := majorLive.merge minorLive
  obtain ⟨r',t',large,keep,closed⟩ :=
    selfSaturated live admitted (S (atom 3 a c))
  apply large.positive
  intro z prefixTable
  apply iff_true_intro
  obtain ⟨w,full,old⟩ := extendWith large closed
    (fun _ _ yes no => large.separate admitted yes no) prefixTable
  have top := lt_succ_self (atom 3 a c)
  have implication := (full.1.imp top).mp
    ((((majorForce.mono left).mono keep) w full).mpr trivial)
  have argument := (((minorForce.mono right).mono keep) w
    (full.atCode (lt_trans (Choice.leftSmall 3 a c) top))).mpr trivial
  exact (old c (lt_succ_self c)).mpr (implication argument)

theorem mp (minor : Valid (names h) (chart selector) a)
    (major : Valid (names h) (chart selector) (atom 3 a c)) :
    Valid (names h) (chart selector) c :=
  fun e admitted => modusPonens admitted (major e admitted) (minor e admitted)

#print axioms exclude
#print axioms Live.complete
#print axioms modusPonens
#print axioms mp
end LTF.RULES.SelfInner
