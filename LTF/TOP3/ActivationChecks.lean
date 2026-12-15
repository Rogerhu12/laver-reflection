import LTF.TOP3.ActivationResult

/-! Definability of the action and relation checks. All quantifiers
range over arithmetic values. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

theorem frozenDef (T : Table s t) :
    Definable₂ (Frozen T) := by
  unfold Definable₂ Frozen
  repeat' first
    | apply dpActionAt
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem basicDef (T : Table s t) (h : M) :
    Definable₂ (Basic T h) := by
  unfold Definable₂ Basic le
  repeat' first
    | apply dpDom
    | apply dpAct
    | apply dpActionAt
    | apply dpRow
    | apply app₂ (frozenDef T)
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem covDef (T : Table s t) (h : M) :
    Definable₂ (Covariant T h) := by
  unfold Definable₂ Covariant
  repeat' first
    | apply dpDom
    | apply dpAct
    | apply dpActionAt
    | apply dpRow
    | apply dpThroughAt
    | apply Relative.dpChainRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem edgeDef (T : Table s t) (h : M) :
    Definable₂ (Edges T h) := by
  unfold Definable₂ Edges le
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem supportDef (T : Table s t) :
    Definable₂ (Support T) := by
  unfold Definable₂ Support le
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpLevel
    | apply app₂ (frozenDef T)
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem levelDef (T : Table s t) (h : M) :
    Definable₄ (fun m b e (_ : M) => Levels T h m b e) := by
  unfold Definable₄ Levels le
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpLevel
    | apply dpActionAt
    | apply dpRow
    | apply dp_and
    | apply dp_or
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_const
    | apply dt_var

theorem baseDef (T : Table s t) (pos : lt (num 0) h) :
    Definable₂ (Base T h) := by
  unfold Definable₂ Base ground
  repeat' first
    | apply dpDom
    | apply dpMem
    | apply dpAct
    | apply dpLevel
    | apply dpActionAt
    | apply dpRow
    | apply app₂ (R := Names.Ok s) (Names.okDef T pos)
    | apply app₂ H6.FiniteGraph.memDef
    | apply (Names.finite T pos).dpPush
    | apply dp_and
    | apply dp_all
    | apply dp_iff
    | apply dp_imp
    | apply dp_lt
    | apply dt_const
    | apply dt_var

#print axioms levelDef
end LTF.TOP3.Command.Heredity.Matrix
