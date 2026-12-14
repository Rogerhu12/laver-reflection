import LTF.TOP3.RelativeStages

/-! A uniform arithmetic predicate for the whole comparison table,
with no reference to an assignment of semantic predicates. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

namespace Stages
open Assembly (box finite Reads cell fromBits fromClosed Difference Member dpPath)

variable {B₀ : M} (c : Chain T h H l X) (p : Env.Finite P B₀)
include c p

theorem stepDef (R : Rows P raw) (b : M) :
    Definable₄ (fun v k z (_ : M) => stage c.series P raw b v k z) := by
  unfold Definable₄ stage Difference Assembly.Missing Denied Member cell addr spanSize S
  repeat' first
    | apply R.dp
    | apply app₄ (coordDef c)
    | apply dpPath c p
    | apply app₂ p.dom
    | apply dp_mark
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem dpStep (R : Rows P raw) (b : M) {e : Nat} {f i j : (Fin e → M) → M}
    (a : DT f) (d : DT i) (w : DT j) :
    DP (fun z => stage c.series P raw b (f z) (i z) (j z)) :=
  app₄ (R := fun v k z (_ : M) => stage c.series P raw b v k z)
    (f := f) (g := i) (h := j) (l := j) (stepDef c p R b) a d w w

theorem lineDef (R : Rows P raw) (A : Look P raw) (b v i : M) :
    Definable (line c.series A b v i) := by
  unfold Definable line Denied S
  repeat' first
    | apply app₁ (A.bitsDef c p)
    | apply dpStep c p R b
    | apply dpPath c p
    | apply dp_not
    | apply dp_lt
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem dpAdmits {e : Nat} {i z : (Fin e → M) → M} (a : DT i) (d : DT z) :
    DP (fun w => Admits c.series (box P) (i w) (z w)) :=
  app₂ (R := Admits c.series (box P)) (f := i) (g := z)
    (LTF.TOP3.Command.admitsDef c (Assembly.finite p)) a d

theorem linesDef (R : Rows P raw) (A : Look P raw) (b : M) :
    Definable₂ (Lines c.series A b) := by
  unfold Definable₂ Lines Closed line Denied spanSize S
  repeat' first
    | apply app₁ (A.bitsDef c p)
    | apply dpStep c p R b
    | apply dpPath c p
    | apply dpAdmits c p
    | apply dp_mark
    | apply dp_not
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_eq
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

#print axioms linesDef
end Stages
end LTF.TOP3.Command.Relative
