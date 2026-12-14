import LTF.TOP3.MatrixProgram

/-! The invariant checking a prefix of the two-sign table can
be used in induction in an arbitrary model of PA. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


private def Both (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B v c i j : M) :=
  Shows L P K R i (plus B v c) (readYes L e atom K R B v c) ∧
  Shows L P K R j (minus B v c) (readNo L e atom K R B v c)

private theorem linesEq (L : Series T h H l) (e : Edit P) (atom : M → M → M → Prop)
    (K R B : M) :
    Lines L e atom K R B = fun v d =>
      ∀ c, lt c d → ∀ i j, Rank.Graph c i j → Both L e atom K R B v c i j := by
  funext v d
  exact propext ⟨by
    intro a c h i j g
    obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value c) g
    exact a c h, fun t c h => t _ h _ _ (Rank.value c)⟩

variable (D : Access L e atom)
include D

private theorem bothDef (K R B : M) : Definable₄ (Both L e atom K R B) := by
  unfold Definable₄ Both Shows Keeps
  repeat' first
    | apply app₄ (D.yesDef K R B)
    | apply app₄ (D.noDef K R B)
    | apply app₂ D.scope
    | apply app₂ (Stack.liveDef K)
    | apply Stack.dpPush
    | apply D.dpReach
    | apply dpPlus
    | apply dpMinus
    | apply dp_all
    | apply dp_and
    | apply dp_iff
    | apply dp_imp
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem Access.linesDef (K R B : M) : Definable₂ (Lines L e atom K R B) := by
  rw [linesEq]
  unfold Definable₂
  repeat' first
    | apply app₄ (bothDef D K R B)
    | apply Rank.dpGraph
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_var

#print axioms Access.linesDef
end LTF.TOP3.Command.Age.Matrix
