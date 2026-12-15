import LTF.Transfer.Language.UniqueFormula

/-! Agreement with the graph used by EquivAr. Its second branch starts
at tag 15, which cannot be the source of any ordinary answer. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model hiding slot
open LaverReflection hiding Prior node
open TransferSlots
variable {M : Type} [Ops M] [IsPA M]

theorem unique {p q q' : M} (a : Answer (num 0) p q) (b : LTF.Transfer.Graph p q') : q = q' := by
  let ρ := ext q' (ext p Fin.elim0)
  change Meets ρ (Transfer.arGraph (slot 0) (slot 1)) at b
  rw [Transfer.arGraph,m_or] at b
  rcases b with ordinary | other
  · have hn : Sequence.Stable 2 (N 0) := ⟨by intros; rfl⟩
    have ht : Sequence.Stable 2 (tag 1 [N 0,slot 0,slot 1]) :=
      Sequence.stable_tag _ (Sequence.st_more hn (Sequence.st_more
        (Sequence.stable_slot (by decide : 0 < 2))
        (Sequence.st_more (Sequence.stable_slot (by decide : 1 < 2)) Sequence.st_nil)))
    exact a.unique ((checkTape ρ ht).mp ordinary)
  rw [m_ex] at other
  obtain ⟨x,block⟩ := other
  rw [m_and,m_eq] at block
  exact (a.notBlock x block.1).elim

#print axioms unique
end LTF.B.FromTape.Translate.Language
