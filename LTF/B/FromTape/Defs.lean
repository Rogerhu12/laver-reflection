import LTF.B.HeadGraph

namespace LTF.B.FromTape
open LTF.A.Model
open LTF.B.HeadCheck
variable {M : Type} [Ops M]

theorem dRuns (a : Raw.A) : Definable₂ (M := M) (Runs a) := by
  refine ⟨[],fun {k} ρ _ => ⟨a.graph (.var (slot (k := k) (0 : Fin 2)))
    (.var (slot (k := k) (1 : Fin 2))),?_⟩⟩
  intro e
  rw [satGraph, val, val, join_slot, join_slot]

theorem dPair {n : Nat} {f g : (Fin n → M) → M} (hf : DT f) (hg : DT g) :
    DT (fun e => pair (f e) (g e)) :=
  dt_mul (dt_pow (dt_const _) hf) (dt_add (dt_mul (dt_const _) hg) (dt_const _))

end LTF.B.FromTape
