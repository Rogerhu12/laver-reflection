import LTF.CHOICE.TapeSchemeRead
import LTF.CHOICE.TapeFixed
import LTF.CHOICE.TapeCollection
import LTF.CHOICE.TapeIndex
import LTF.CHOICE.TapeUnproved
import LTF.CHOICE.TapeWF
import LTF.CHOICE.TapeValid

namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF)
open LaverReflection (prfTE)
variable {M : Type} [Ops M] [IsPA M] {s : M}

theorem axiomsTE (hs : Consistent s) :
    Tape.Axioms (table hs).raw (fun _ => False) where
  fixed := fun _ f => fixedValid hs f
  separation := by
    intro n p h e
    exact ((table hs).raw.separationAtTicket (n := n) h.1 h.2 e).mpr (slices hs h.1 e)
  replacement := by
    intro n p h e
    rw [replacementEq]
    exact ((table hs).raw.replacementAtTicket (n := n) h.1 h.2 e).mpr (images hs h.1 e)
  extra := fun _ a => a.elim

theorem countermodel (ρ : Fin 2 → M) (w : WF (ρ 0))
    (no : ¬ ∃ d, Tape.ProofAt prfTE ρ d) :
    ∃ X : Type, ∃ W : World M X, ∃ k : W.NumberOps,
      Base W.mem ∧ (∃ t, G.InductiveSet W.mem t) ∧ Tape.Axioms W (fun _ => False) ∧
      (∀ d, Tape.Instances W k d) ∧ ¬ W.Valid (ρ 0) := by
  obtain ⟨s,hs,h⟩ := reject ρ w no
  exact ⟨(table hs).Domain,(table hs).raw,numbers hs,base hs,inductiveRow hs,
    axiomsTE hs,instances hs (numbers hs),h⟩

theorem forwardOfModels
    (preserve : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin 2 → M) (d : M),
      Tape.GraphAt ρ → Tape.ProofAt Transfer.prfPlus ρ d →
      ∀ (X : Type) (W : World M X) (k : W.NumberOps),
        Base W.mem → (∃ t, G.InductiveSet W.mem t) → Tape.Axioms W (fun _ => False) →
        (∀ b, Tape.Instances W k b) → W.Valid (ρ 0)) : Tape.Forward := by
  intro M ops pa ρ d g p
  apply Classical.byContradiction
  intro no
  obtain ⟨X,W,k,b,i,a,t,rejected⟩ := countermodel ρ (Tape.wfPlus ρ d p) no
  exact rejected (preserve M ρ d g p X W k b i a t)

#print axioms axiomsTE
#print axioms countermodel
#print axioms forwardOfModels
end LTF.CHOICE.Henkin
