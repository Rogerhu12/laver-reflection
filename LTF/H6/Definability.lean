import LTF.H6.Names
import LTF.A.HoldsCollection

namespace LTF.H6.FiniteGraph
open Laver.Arith LTF.A.Model
open LTF.H6.Names (domain mem)
open LTF.H6.Names.Code (memF domF)
variable {M : Type} [Ops M] {P : M → M → Prop}

theorem defRel (p : Form 2)
    (spec : ∀ ρ : Fin 2 → M, sat ρ p ↔ P (ρ 0) (ρ 1)) : Definable₂ P := by
  have e : (fun ρ : Fin 2 → M => P (ρ 0) (ρ 1)) = (fun ρ => sat ρ p) :=
    funext fun ρ => propext (spec ρ).symm
  unfold Definable₂
  rw [e]
  exact Cutoff.dp_sat p (fun ρ => ρ) dt_var

theorem memDef : Definable₂ (mem (M := M)) :=
  defRel (memF (.var 0) (.var 1)) (fun ρ => Names.Code.sat_mem ρ _ _)

theorem domainDef : Definable₂ (domain (M := M)) :=
  defRel (domF (.var 0) (.var 1)) (fun ρ => Names.Code.sat_dom ρ _ _)

end LTF.H6.FiniteGraph
