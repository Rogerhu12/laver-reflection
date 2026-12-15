import LTF.TOP3.RelativeIndex

/-! PA induction on the comparison index. No external finite bound
on the number of layers is used. Five steps at each index pay for
the two movements and the lower transitivity test. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Tower
variable (J : Tower L R g m)

variable {X : M} {B : M → M → M → M → Prop}

def cost (i : M) := mul (num 5) i

theorem costStep (i : M) : cost (S i) = S (S (S (S (S (cost i))))) := by
  unfold cost
  rw [mul_succ]
  have five : (num 5 : M) = S (S (S (S (S (num 0))))) := by
    rw [numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
  rw [five,add_succ,add_succ,add_succ,add_succ,add_succ,add_zero]

def Compatible (J : Tower L R g m) (k : M) :=
  le (S k) m → J.Switch k (S k) (cost k) ∧ J.Switch (S k) k (cost k)

private theorem dpCheck (c : Chain T h H l X) (p : Env.Finite P b)
    (a : Grades P raw g m) (db : Definable₄ B)
    {q : Nat} {u v w : (Fin q → M) → M} (du : DT u) (dv : DT v) (dw : DT w) :
    DP (fun z => check c.series P g B (u z) (v z) (w z)) :=
  app₄ (R := fun i k n (_ : M) => check c.series P g B i k n)
    (checkDef c p a db) du dv dw dw

theorem compatibleDef (c : Chain T h H l X) (p : Env.Finite P b)
    (J : Tower c.series R g m) (r : J.Readable) : Definable J.Compatible := by
  obtain ⟨B,d,f⟩ := r
  let Q := check c.series P g B
  have eq : J.Compatible = fun k =>
      le (S k) m → Q k (S k) (cost k) ∧ Q (S k) k (cost k) := by
    funext k
    apply propext
    constructor
    · intro g u
      have v := le_of_lt (lt_of_lt_of_le (lt_succ_self _) u)
      exact ⟨(J.via f v u).mp (g u).1,(J.via f u v).mp (g u).2⟩
    intro g u
    have v := le_of_lt (lt_of_lt_of_le (lt_succ_self _) u)
    exact ⟨(J.via f v u).mpr (g u).1,(J.via f u v).mpr (g u).2⟩
  rw [eq]
  unfold Definable Q cost le S
  repeat' first
    | apply dpCheck c p J.grades d
    | apply dp_imp
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_mul
    | apply dt_var
    | apply dt_const

theorem compatible (c : Chain T h H l X) (p : Env.Finite P b)
    (J : Tower c.series R g m) (r : J.Readable) (i : M) : J.Compatible i := by
  apply induction_on i (compatibleDef c p J r)
  · exact fun h => ⟨J.bottomLeft h _,J.bottomRight h _⟩
  intro k ih h
  have t := le_of_lt (lt_of_lt_of_le (lt_succ_self _) h)
  rw [costStep]
  exact ⟨J.switchStep t h (ih t).1,J.switchStep h t (ih t).2⟩

#print axioms compatible
end Tower
end LTF.TOP3.Command.Relative
