import LTF.TOP3.ExpiryCheck

/-! A single uniform PA construction supplies any prescribed number
of layers, each with its own admissible supports. -/
namespace LTF.TOP3.Command.Heredity.LayerCode
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}
open Matrix
variable {r : M}

theorem preparedDef (T : Table s t) (pos : lt (num 0) h) :
    Definable (Prepared T h) := by
  unfold Definable Prepared Domain
  apply dp_ex
  apply dp_ex
  apply dp_ex
  exact dp_and
    (dp_and (app₂ (basicDef T h) (dt_var 2) (dt_var 1))
      (app₂ (covDef T h) (dt_var 2) (dt_var 1)))
    (dp_and (app₂ (edgeDef T h) (dt_var 2) (dt_var 1))
      (dp_and (app₂ (supportDef T) (dt_var 2) (dt_var 1))
        (dp_and (app₄ (gradingDef T h) (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
          (dp_and (app₄ (originDef T pos) (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))
            (app₄ (requestDef T h) (dt_var 3) (dt_var 2) (dt_var 1) (dt_var 0))))))

theorem build (T : Table s t) (pos : lt (num 0) h) (m : M) :
    ∃ b : M, ∃ P : Slots T h M, ∃ raw : M → M → M → Prop, ∃ rank : M → M,
      Env.Finite P b ∧ Graded P raw rank m := by
  have z := store (Names.finite T pos) (Graded.zero T pos)
  exact unfoldTable (induction_on m (preparedDef T pos) z (fun _ g => more g))

#print axioms build
end LTF.TOP3.Command.Heredity.LayerCode