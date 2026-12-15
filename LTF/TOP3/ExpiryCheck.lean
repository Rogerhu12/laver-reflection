import LTF.TOP3.ExpiryMatrix

/-! These checks are on fixed first-order graphs in PA. The sizes
of the slots and the grade interval are separate variables. -/
namespace LTF.TOP3.Command.Heredity.LayerCode
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}
open Matrix
variable {r : M}

theorem gradingDef (T : Table s t) (h : M) : Definable₄ (Grading T h) := by
  unfold Definable₄ Grading le S
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply app₄ (R := fun b e i x => get b e i = x) getDef
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem originDef (T : Table s t) (pos : lt (num 0) h) :
    Definable₄ (Origin T h) := by
  unfold Definable₄ Origin ground S
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply app₄ (R := fun b e i x => get b e i = x) getDef
    | apply dpActionAt
    | apply dpRow
    | apply app₂ (R := Names.Ok s) (Names.okDef T pos)
    | apply app₂ H6.FiniteGraph.memDef
    | apply (Names.finite T pos).dpPush
    | apply dp_and
    | apply dp_all
    | apply dp_ex
    | apply dp_iff
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem requestDef (T : Table s t) (h : M) : Definable₄ (Request T h) := by
  unfold Definable₄ Request le S
  repeat' first
    | apply dpRespect
    | apply app₄ (smallDef T h)
    | apply app₄ (movesDef T h)
    | apply app₄ (R := fun b e i x => get b e i = x) getDef
    | apply dpRead
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_iff
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

#print axioms requestDef
end LTF.TOP3.Command.Heredity.LayerCode