import LTF.TOP3.OrbitAddress
import LTF.TOP3.OrbitTable

/-! Definability of table correctness. In particular there is no
quantification over external predicates or columns in the induction. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {e : Edit P} {atom : M → M → Prop}
  {n : Nat} {a b f : (Fin n → M) → M}

theorem dpPos (u : DT a) (v : DT b) (w : DT f) :
    DP (fun z => Pos (a z) (b z) (f z)) :=
  dp_mark u (dt_pair v (dt_const _)) w

theorem dpNeg (u : DT a) (v : DT b) (w : DT f) :
    DP (fun z => Neg (a z) (b z) (f z)) :=
  dp_mark u (dt_pair v (dt_const _)) w

namespace Addressed
variable (D : Addressed L e atom)
include D

theorem dpReach (u : DT a) (v : DT b) (w : DT f) :
    DP (fun z => Reach L P (a z) (b z) (f z)) :=
  app₄ D.reach u v w (dt_const (num 0))

theorem readPos : Definable₄ (ReadPos L e atom) := by
  unfold Definable₄ ReadPos Denied Projected Height.Nonleaf opposite arrow quant LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply dpPos
    | apply dpNeg
    | apply app₄ D.switch
    | apply D.dpReach
    | apply app₂ D.read
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem written : Definable₄ (fun v c r (_ : M) => Written L e atom v c r) := by
  unfold Definable₄ Written Closed Denied S
  repeat' first
    | apply dpPos
    | apply dpNeg
    | apply app₂ D.scope
    | apply D.dpReach
    | apply app₄ D.readPos
    | apply dp_and
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_iff
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem good : Definable₂ (Good L e atom) := by
  have eq : Good L e atom = (fun v d => ∀ c, lt c d → ∀ r, r = depth c →
      Written L e atom v c r) := by
    funext v d
    exact propext ⟨fun g c h _ e => e.symm ▸ g c h,fun g c h => g c h _ rfl⟩
  rw [eq]
  unfold Definable₂
  repeat' first
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_lt
    | apply app₄ D.written (l := fun _ => (num 0 : M))
    | apply app₂ depthDef
    | apply dt_var
    | apply dt_const

theorem denial {R : M → Prop} (u : Definable R) (r : M) :
    Definable (Denied L P r R) := by
  unfold Definable Denied
  repeat' first
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply D.dpReach
    | apply app₁ u
    | apply dt_var
    | apply dt_const

end Addressed
#print axioms Addressed.good
end LTF.TOP3.Command
