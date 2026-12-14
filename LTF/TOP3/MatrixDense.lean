import LTF.TOP3.MatrixResolve

/-! Internal induction provides a simultaneous choice with an
arbitrary remaining length, measured by the exact syntactic depth. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {w z o : StateAt L P K j} {X : M}

theorem choose (C : Chain T h H l X) (p : Env.Finite P b)
    (g : Lines C.series e atom K R B v d) (f : Leaves C.series P atom K R d)
    (q : le (add R j) H) (l : lt c d) (u : Spare j c) :
    Choice C.series P K j R B v c := by
  let A := fun z => lt z d → Spare j z → ChooseAt C.series P K j R B v z
  have a : Definable A := dp_imp (dp_lt (dt_var 0) (dt_const d))
    (dp_imp (spareDef j) (chooseDef C p K j R B v))
  suffices A c from (g.choiceIff q l u.low).mpr (this l u)
  apply strong_induction_on c a
  intro x ih hx t
  apply (g.choiceIff q hx t.low).mp
  have prior (y : M) (s : lt y x) (b : Spare j y) : Choice C.series P K j R B v y := by
    have l := lt_trans s hx
    exact (g.choiceIff q l b.low).mpr (ih y s l b)
  by_cases h : Height.Nonleaf x
  · rcases h with ⟨z,rfl⟩|⟨z,w,rfl⟩|⟨i,z,rfl⟩
    · exact g.flipChoice q hx t (prior z (Height.negSmall _) t.flip)
    · exact g.impChoice q hx t (prior z (Height.left ..) t.parts.1)
        (prior w (Height.right ..) t.parts.2)
    exact g.quantChoice q hx t
  exact g.leafChoice q hx t h f

#print axioms choose
end LTF.TOP3.Command.Age.Matrix
