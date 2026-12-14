import LTF.TOP3.LookPath

/-! Transport and extension keep a path of the same length. -/
namespace LTF.TOP3.Command.Relative.Look
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Original)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v q x y z n m : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop} {rank : M → M}

variable (p : Env.Finite P b) (R : Rows P raw)
include p R

theorem pathUp (o : P.ok u x) (l : le u v) (t : lt v s)
    (a : path raw u x n) : path raw v x n := by
  let Q := fun n => ∀ x, P.ok u x → path raw u x n → path raw v x n
  have d : Definable Q := by
    unfold Definable Q
    repeat' first
      | apply app₂ p.dom
      | apply dpPath R
      | apply dp_all
      | apply dp_imp
      | apply dt_var
      | apply dt_const
  suffices Q n from this x o a
  apply induction_on n d
  · exact fun x _ _ => pathZero _ _ _
  intro i ih x g test
  obtain ⟨y,e,f⟩ := pathStep.mp test
  exact pathStep.mpr ⟨y,R.up g l t e,ih y (R.member g e) f⟩

theorem pathMove (o : P.ok u x) (row : Row T h j) (lim : lt (T.action j u) s)
    (a : path raw u x n) : path raw (T.action j u) (P.push j x) n := by
  let Q := fun n => ∀ x y, P.ok u x → P.push j x = y →
    path raw u x n → path raw (T.action j u) y n
  have d : Definable Q := by
    unfold Definable Q
    repeat' first
      | apply app₂ p.dom
      | apply dpPath R
      | apply p.dpPush
      | apply dp_all
      | apply dp_imp
      | apply dt_var
      | apply dt_const
  suffices Q n from this x _ o rfl a
  apply induction_on n d
  · exact fun _ _ _ _ _ => pathZero _ _ _
  rintro i ih x _ g rfl test
  obtain ⟨y,e,f⟩ := pathStep.mp test
  exact pathStep.mpr ⟨_,R.move g row lim e,ih y _ (R.member g e) rfl f⟩

#print axioms pathUp
#print axioms pathMove
end LTF.TOP3.Command.Relative.Look
