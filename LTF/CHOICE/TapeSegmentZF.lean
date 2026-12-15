import LTF.CHOICE.TapeSegmentRows
import LTF.CHOICE.TapeChoiceRead
import LTF.CHOICE.TapeSchemeRead
import LTF.CHOICE.TapeValid

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})

theorem axioms {l : X} (lim : G.Limit r l) (stage : G.RankStage r l A)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l) (tr : G.Closed r A)
    (full : ∀ x, r x A → ∀ y, G.Sub r y x → r y A)
    (B : Base (D.world A x₀).mem)
    (inf : ∃ t, G.InductiveSet (D.world A x₀).mem t)
    (well : ∀ x, ∃ W, Collapse.WellOrdered (D.world A x₀).mem x W) :
    Tape.Axioms (D.world A x₀) Tape.AddedChoice where
  fixed _ f := Scheme.zfValid B inf f
  separation := by
    intro n p h e
    exact ((D.world A x₀).separationAtTicket (n := n) h.1 h.2 e).mpr
      (D.segmentSlice A x₀ h.1 e full)
  replacement := by
    intro n p h e
    rw [Henkin.replacementEq]
    exact ((D.world A x₀).replacementAtTicket (n := n) h.1 h.2 e).mpr
      (D.segmentImage A x₀ h.1 e lim stage tr reg)
  extra := by
    intro p h
    unfold Tape.AddedChoice at h
    rw [h]
    exact Scheme.choiceValid B well

#print axioms axioms
end LTF.CHOICE.TapeModel.Data
