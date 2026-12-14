import LTF.TOP3.MatrixBindDef

/-! Arithmetic programs for reading each sign, including the
different ages of the two branches of an implication. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable (D : Access L e atom)
include D

theorem Access.yesDef (K R B : M) : Definable₄ (readYes L e atom K R B) := by
  unfold Definable₄ readYes caseOf joinYes Earlier Height.Nonleaf opposite arrow quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply D.dpBindYes
    | apply D.dpRead
    | apply dpPlus
    | apply dpMinus
    | apply dpLink (left := Rank.no) (right := Rank.yes) Rank.noDef Rank.yesDef
    | apply dpLink (left := Rank.yes) (right := Rank.yes) Rank.yesDef Rank.yesDef
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_not
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

theorem Access.noDef (K R B : M) : Definable₄ (readNo L e atom K R B) := by
  unfold Definable₄ readNo caseOf joinNo Earlier deny Denied Height.Nonleaf opposite arrow quant
    LTF.H.pack S
  simp only [List.foldr]
  repeat' first
    | apply D.dpBindNo
    | apply D.dpRead
    | apply D.dpReach
    | apply dpGate
    | apply dpPlus
    | apply dpMinus
    | apply dpLink (left := Rank.yes) (right := Rank.no) Rank.yesDef Rank.noDef
    | apply dpLink (left := Rank.no) (right := Rank.no) Rank.noDef Rank.noDef
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_not
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_add
    | apply dt_pair
    | apply dt_const
    | apply dt_var

#print axioms Access.noDef
#print axioms Access.yesDef
end LTF.TOP3.Command.Age.Matrix
