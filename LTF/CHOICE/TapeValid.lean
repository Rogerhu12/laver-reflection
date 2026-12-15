import LTF.CHOICE.TapeDecode
import LTF.CHOICE.TapeSound

namespace LTF.CHOICE.Tape
open LTF.A.Model LTF.B.FromTape LTF.DESCENT
open LTF.LA2.Checker (WF Absent)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
variable {A : M → Prop} {R : H.Prior M} {k : w.NumberOps}

open LTF.Transfer
open LaverReflection (prfTE slot)

theorem soundPlus (ρ : Fin 2 → M) (d : M) (pr : ProofAt prfPlus ρ d)
    (ax : Axioms w AddedChoice) (inst : Instances w k d) : w.Valid (ρ 0) :=
  (Source.Depth3.decodePlus (ext d ρ) pr).sound ax inst

theorem soundTE (ρ : Fin 2 → M) (d : M) (pr : ProofAt prfTE ρ d)
    (ax : Axioms w (fun _ => False)) (inst : Instances w k d) : w.Valid (ρ 0) :=
  (Source.Depth3.decodeTE (ext d ρ) pr).sound ax inst

theorem soundFive (ρ : Fin 5 → M) (pr : sat ρ I.Direct.independent.proof)
    (ax : Axioms w (fun _ => False)) (inst : Instances w k (ρ 2)) : w.Valid (ρ 0) :=
  (ordinary ((Source.proof_iff ρ).mp pr)).sound ax inst

theorem Axioms.withChoice (ax : Axioms w (fun _ => False)) (ac : w.Valid choiceCode) :
    Axioms w AddedChoice where
  fixed := ax.fixed
  separation := ax.separation
  replacement := ax.replacement
  extra := by
    intro q h
    unfold AddedChoice at h
    rwa [h]

#print axioms soundPlus
#print axioms soundTE
#print axioms soundFive
end LTF.CHOICE.Tape
