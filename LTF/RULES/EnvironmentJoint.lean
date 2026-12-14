import LTF.RULES.EnvironmentArchive
import LTF.RULES.AgreementSigns

/-! Two arbitrary admitted assignments have one actual common upper
environment for every low well-formed formula on whose free variables
they agree. Numeric domination and every archived value are proved
from the construction, not assumed by the final joint theorem. -/
namespace LTF.RULES.EnvironmentOrder
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M] {cut e f g : M}

theorem Below.trans (left : Below e f) (right : Below f g) : Below e g :=
  EnvironmentArchive.belowTrans left right

theorem Covers.trans (left : Covers cut e f) (right : Covers cut f g) :
    Covers cut e g := by
  intro i x read
  rcases left i x read with default | atName | ⟨j,large,atArchive⟩
  · exact .inl default
  · exact right i x atName
  · rcases right j x atArchive with default | samePlace | newArchive
    · exact .inl default
    · exact .inr (.inr ⟨j,large,samePlace⟩)
    · exact .inr (.inr newArchive)

theorem Relation.trans (left : Relation cut e f) (right : Relation cut f g) :
    Relation cut e g :=
  ⟨left.1,left.2.1.trans right.2.1,left.2.2.1.trans right.2.2.1,
    le_trans left.2.2.2 right.2.2.2⟩
end LTF.RULES.EnvironmentOrder

namespace LTF.RULES.EnvironmentJoint
open LTF.A.Model LTF.H6
open Assignment (Admissible)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h e f c : M}

/-- The common environment serves all agreeing formulas below the
same internal cutoff, not one previously selected standard formula. -/
theorem common (left : Admissible (names h) e) (right : Admissible (names h) f)
    (cut : M) :
    ∃ g, Admissible (names h) g ∧
      EnvironmentOrder.Relation cut e g ∧ EnvironmentOrder.Relation cut f g ∧
      ∀ c, WF c → lt c cut → DistAgreement.Agree c e f →
        DistAgreement.Agree c e g ∧ DistAgreement.Agree c f g := by
  obtain ⟨b,typedB,sup⟩ := EnvironmentMax.common left right
  obtain ⟨v,typedV,first,archiveE⟩ := EnvironmentArchive.archive left typedB cut
  obtain ⟨w,typedW,second,archiveF⟩ := EnvironmentArchive.archive right typedV cut
  obtain ⟨g,typedG,last,high⟩ := EnvironmentArchive.enlarge typedW cut (add e f)
  have all := first.trans (second.trans last)
  have storedE := archiveE.move
    (EnvironmentArchive.retainsTrans second.2.2.2 last.2.2.2)
  have storedF := archiveF.move last.2.2.2
  have leftRelation : EnvironmentOrder.Relation cut e g :=
    ⟨EnvironmentOrder.admitted left,sup.left.trans all.1,storedE.covers,
      le_trans (le_add_right e f) high⟩
  have rightRelation : EnvironmentOrder.Relation cut f g :=
    ⟨EnvironmentOrder.admitted right,sup.right.trans all.1,storedF.covers,
      le_trans (le_add_left e f) high⟩
  refine ⟨g,typedG,leftRelation,rightRelation,?_⟩
  intro c formed low same
  have tail := all.2.2.1.agree formed low
  exact ⟨(sup.agreeLeft same).trans tail,(sup.agreeRight same).trans tail⟩

/-- All four original global sign implications hold at one target
assignment. This gives directed joint transport, not an equivalence
of the signs at the two original assignments. -/
theorem preservePair (left : Admissible (names h) e)
    (right : Admissible (names h) f) (formed : WF c)
    (same : DistAgreement.Agree c e f) :
    ∃ g, Admissible (names h) g ∧
      (Free.Positive (names h) (chart selector) c e →
        Free.Positive (names h) (chart selector) c g) ∧
      (Free.Negative (names h) (chart selector) c e →
        Free.Negative (names h) (chart selector) c g) ∧
      (Free.Positive (names h) (chart selector) c f →
        Free.Positive (names h) (chart selector) c g) ∧
      (Free.Negative (names h) (chart selector) c f →
        Free.Negative (names h) (chart selector) c g) := by
  obtain ⟨g,typed,le,ri,agree⟩ := common left right (S c)
  have both := agree c formed (lt_succ_self c) same
  have l := AgreementSigns.preserve (h := h) formed (lt_succ_self c) le both.1
  have r := AgreementSigns.preserve (h := h) formed (lt_succ_self c) ri both.2
  exact ⟨g,typed,l.1,l.2,r.1,r.2⟩

#print axioms common
#print axioms preservePair
end LTF.RULES.EnvironmentJoint
