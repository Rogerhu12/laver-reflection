import LTF.TOP3.MatrixChoice

/-! A numerical statement suitable for strong induction over
all formula codes, regardless of how many binders they contain. -/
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

private def Cert (L : Series T h H l) (P : Slots T h M) (K j R B v c r i k : M) :=
  ∀ n x a, Ticket L P K j (add r n) x a →
    ∃ y u, Ticket L P K j n y u ∧ Stack.Push j x y ∧ Reach L P (add R j) a u ∧
      (Earlier i j (plus B v c) y u ∨ Earlier k j (minus B v c) y u)

private theorem certDef (C : Chain T h H l X) (p : Env.Finite P b) (K j R B v : M) :
    Definable₄ (Cert C.series P K j R B v) := by
  have f : Definable₂ (Reach C.series P (add R j)) :=
    app₄ (R := fun r a u (_ : M) => Reach C.series P r a u) (reachDef C p)
      (dt_const _) (dt_var 0) (dt_var 1) (dt_var 1)
  unfold Definable₄ Cert Earlier
  repeat' first
    | apply dpTicket C p K j
    | apply app₂ f
    | apply Stack.dpPush
    | apply app₄ Stack.linkDef
    | apply dpPlus
    | apply dpMinus
    | apply dp_all
    | apply dp_imp
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dt_add
    | apply dt_const
    | apply dt_var

theorem chooseDef (C : Chain T h H l X) (p : Env.Finite P b) (K j R B v : M) :
    Definable (ChooseAt C.series P K j R B v) := by
  have t : ChooseAt C.series P K j R B v =
      fun c => ∀ r i k, r = depth c → Rank.Graph c i k → Cert C.series P K j R B v c r i k := by
    funext c
    apply propext
    constructor
    · rintro h r i k rfl f
      obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value c) f
      exact h
    exact fun h => h _ _ _ rfl (Rank.value c)
  rw [t]
  unfold Definable
  repeat' first
    | apply app₄ (certDef C p K j R B v)
    | apply Rank.dpGraph
    | apply app₂ depthDef
    | apply dp_all
    | apply dp_imp
    | apply dt_var

#print axioms chooseDef
end LTF.TOP3.Command.Age.Matrix
