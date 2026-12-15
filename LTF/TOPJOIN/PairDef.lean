import LTF.TOPJOIN.Pair

/-! Arithmetic descriptions of the transported pairs.  Supports,
variables and later rows are all internal to the PA model. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v d f q x y z l r a c E : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

theorem twoDef (g : Graded P raw rank s) (p : Env.Finite P b) :
    Definable₄ (Two p raw) := by
  unfold Definable₄ Two
  apply dp_all
  apply dp_iff
  · exact (presentDef g p).dp (dt_var 1) (dt_var 0) (dt_var 4)
  exact dp_or ((fullDef g p).dp (dt_var 1) (dt_var 0) (dt_var 2))
    ((fullDef g p).dp (dt_var 1) (dt_var 0) (dt_var 3))

theorem doubleDef (g : Graded P raw rank s) (p : Env.Finite P b) :
    Definable₄ (Double g p) := by
  have eq (u x y z : M) : Double g p u x y z ↔
      (slots g p).ok u x ∧ (slots g p).ok u y ∧ (slots g p).ok u z ∧
      ∀ j v a X Y Z, Row T h j → ActionAt T j u a → le a v → lt v s →
        P.push j x = X → P.push j y = Y → P.push j z = Z → Two p raw v X Y Z := by
    constructor
    · rintro ⟨a,b,c,m⟩
      refine ⟨a,b,c,?_⟩
      rintro j v _ _ _ _ r ⟨_,rfl⟩ d e rfl rfl rfl
      exact m _ _ r d e
    rintro ⟨a,b,c,m⟩
    exact ⟨a,b,c,fun j v r d e => m _ _ _ _ _ _ r ⟨r.small,rfl⟩ d e rfl rfl rfl⟩
  unfold Definable₄
  simp only [eq]
  unfold le
  repeat' first
    | apply app₄ (twoDef g p)
    | apply app₂ (finite g p).dom
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_const
    | apply dt_var

theorem orderedDef (g : Graded P raw rank s) (p : Env.Finite P b) :
    Definable₄ (Ordered g p) := by
  unfold Definable₄ Ordered
  repeat' first
    | apply app₄ (doubleDef g p)
    | apply dp_ex
    | apply dp_and
    | apply dt_var

#print axioms orderedDef
end LTF.TOP3.Command.Heredity.Expiry.Graph
