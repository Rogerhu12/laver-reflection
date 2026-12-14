import LTF.RULES.RankTailResponsePatch
import LTF.RULES.RankTailMajorWindow

/-! Read the actual old raw rules from the response table used for
finite coding. This supplies window validity of that old reading;
no logical closure is inferred merely from its source signs. -/
namespace LTF.RULES.RankTail.Coded
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s cut t z q c e : M}

theorem responseValidAt
    (table : GlobalFiniteTable h p s cut t)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (Truncate.Read (Terminal z) c e ↔ mark t c e))
    (small : lt (pair c e) cut) : MajorWindow.ValidAt (Terminal z) h q c e := by
  intro admitted
  refine ⟨?_,?_,?_⟩
  · intro x y a d shape wf safe sub rank
    subst c
    have formed : WF (KeyTruth.instCode x a d) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro x wf) (RawTree.substWF wf sub)
    obtain ⟨row,checked,reads⟩ := table.1 (KeyTruth.instCode x a d) e admitted small
    have top := lt_succ_self (KeyTruth.instCode x a d)
    exact (matching _ e formed admitted small).mpr
      ((reads _ top).mp (checked.2.1 x y a d top wf safe sub))
  · intro i a b shape wa wb fresh rank
    subst c
    have formed : WF (DistGeneral.code i a b) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro i (RawTree.wfImpIntro wa wb))
        (RawTree.wfImpIntro wa (RawTree.wfAllIntro i wb))
    obtain ⟨row,checked,reads⟩ := table.1 (DistGeneral.code i a b) e admitted small
    have top := lt_succ_self (DistGeneral.code i a b)
    exact (matching _ e formed admitted small).mpr
      ((reads _ top).mp (checked.2.2.1 i a b wa wb fresh top))
  · intro i a shape wf rank yes
    subst c
    obtain ⟨row,checked,reads⟩ := table.1 (atom 4 i a) e admitted small
    have top := lt_succ_self (atom 4 i a)
    have headBit := (reads _ top).mpr
      ((matching _ e (RawTree.wfAllIntro i wf) admitted small).mp yes)
    have bodyBit := checked.2.2.2.2.1 i a wf top headBit
    have bodyPoint := MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 4 i a)) small
    exact (matching a e wf admitted bodyPoint).mpr
      ((reads a (lt_trans (Choice.rightSmall 4 i a) top)).mp bodyBit)

theorem responseWindowValid {plan seed n start bottom : M}
    (table : GlobalFiniteTable h p s cut t)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (Truncate.Read (Terminal z) c e ↔ mark t c e))
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le q n) (atBottom : Lookup plan (num 0) bottom)
    (room : le bottom cut) :
    MajorWindow.Valid (Terminal z) h plan q := by
  intro c e window read small
  exact responseValidAt table matching
    (lt_of_lt_of_le small (le_trans (built.belowFirst inside read atBottom) room))

#print axioms responseValidAt
#print axioms responseWindowValid
end LTF.RULES.RankTail.Coded
