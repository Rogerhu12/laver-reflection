import LTF.CHOICE.TapeDecode
import LTF.CHOICE.TapeGeneral

namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.B.FromTape
open LTF.LA2.Checker (WF)
open LaverReflection (prfTE)
open LTF.CHOICE.Tape (ProofAt)
variable {M : Type} [Ops M] [IsPA M]

theorem outputTE (ρ : Fin 2 → M) (h : Built (ρ 0)) :
    ∃ d, ProofAt prfTE ρ d := by
  obtain ⟨d,cert⟩ := h.out (num 0) (num 0) (num 0)
  refine ⟨d,Source.Depth3.encodeTE (ext d ρ) ?_⟩
  exact (Source.proof_iff _).mp cert

theorem reject (ρ : Fin 2 → M) (w : WF (ρ 0)) (h : ¬ ∃ d, ProofAt prfTE ρ d) :
    ∃ s, ∃ hs : Consistent s, ¬ (table hs).raw.Valid (ρ 0) := by
  have miss : ¬ Built (ρ 0) := fun cert => h (outputTE ρ cert)
  exact ⟨_,negConsistent w miss,refute w miss⟩

#print axioms outputTE
#print axioms reject
end LTF.CHOICE.Henkin
