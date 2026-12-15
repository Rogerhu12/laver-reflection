import LTF.CHOICE.ArTransfer
import LTF.CHOICE.TapeCollection
import LTF.CHOICE.TapeIndex
import LTF.CHOICE.TapeUnproved
import LTF.CHOICE.TapeWF
import LTF.CHOICE.TapeValid

/-! Reduction of the original closed PA sentence to the construction of
a suitable extension. The construction does not get the conclusion q,
its arithmetic trace or the assumed proof, only a bound on the orders
of the required embedding axioms. -/
namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.Transfer

def Realized {M X : Type} [Ops M] [IsPA M] (w : World M X) (d : M) :=
  ∃ (Y Z : Type) (v : World M Y) (s : Z → Z → Prop) (k : v.NumberOps),
    Nonempty (Comparison w v s) ∧ Tape.Axioms v Tape.AddedChoice ∧ Tape.Instances v k d

def ExtensionConstruction : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (s : M) (hs : Henkin.Consistent s) (d : M),
    Realized (Henkin.table hs).raw d

theorem readback {M X : Type} [Ops M] [IsPA M] {w : World M X}
    {ρ : Fin 2 → M} {d : M} (g : Tape.GraphAt ρ) (p : Tape.ProofAt prfPlus ρ d)
    (u : Realized w d) : w.Valid (ρ 0) := by
  obtain ⟨Y,Z,v,s,k,⟨C⟩,a,e⟩ := u
  exact C.transfer g (Tape.soundPlus ρ d p a e)

theorem forward (realize : ExtensionConstruction) : Tape.Forward := by
  intro M ops pa ρ d g p
  apply Classical.byContradiction
  intro no
  obtain ⟨s,hs,h⟩ := Henkin.reject ρ (Tape.wfPlus ρ d p) no
  exact h (readback g p (realize M s hs d))

theorem conservation (realize : ExtensionConstruction) :
    Laver.Arith.PA (EquivAr prfPlus LaverReflection.prfTE) :=
  Tape.equivAr (forward realize)

#print axioms conservation
end LTF.CHOICE
