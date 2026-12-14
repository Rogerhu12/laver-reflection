import LTF.TOP3.MatrixTwin

/-! The simultaneous induction predicate quantifies over PA ages
and the actual admissible addresses. Its rank parameters are supplied
by the unique arithmetic graph. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

private def Two (L : Series T h H l) (P : Slots T h M) (K R B v : M)
    (F : M → M → Prop) (a b i j : M) :=
  Twin L P K R i F (plus B v a) (plus B v b) ∧
  Twin L P K R j F (minus B v a) (minus B v b)

private theorem twoDef (c : Chain T h H l X) (p : Env.Finite P b)
    (K R B v : M) (f : Definable₂ F) :
    Definable₄ (Two c.series P K R B v F) := by
  unfold Definable₄ Two Twin Matches addr
  repeat' first
    | apply app₄ (activeDef c p)
    | apply app₂ (Stack.liveDef K)
    | apply app₂ f
    | apply dpPlus
    | apply dpMinus
    | apply dp_all
    | apply dp_imp
    | apply dp_and
    | apply dp_iff
    | apply dt_pair
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem correspondsDef (c : Chain T h H l X) (p : Env.Finite P b)
    (K R B v : M) (f : Definable₂ F) :
    Definable₂ (Corresponds c.series P K R B v F) := by
  have eq : Corresponds c.series P K R B v F =
      fun a u => ∃ i j, Rank.Graph a i j ∧ Rank.Graph u i j ∧ Two c.series P K R B v F a u i j := by
    funext a u
    apply propext
    constructor
    · rintro ⟨⟨l,r⟩,t⟩
      refine ⟨_,_,Rank.value a,?_,t⟩
      rw [l,r]
      exact Rank.value u
    rintro ⟨i,j,h,k,t⟩
    obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value a) h
    exact ⟨Rank.unique h (Rank.value u),t⟩
  rw [eq]
  unfold Definable₂
  repeat' first
    | apply app₄ (twoDef c p K R B v f)
    | apply Rank.dpGraph
    | apply dp_ex
    | apply dp_and
    | apply dt_var

#print axioms correspondsDef
end LTF.TOP3.Command.Age.Matrix
