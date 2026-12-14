import LTF.TOP3.RelativeRows

/-! The induction predicate for a table with any internal number
of completed comparisons is arithmetically definable. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Grades Original)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {g : M → M} {R : Rows P raw}

namespace Assembly
variable {U V : M → Prop} {A B : Relation P r} {X : M}

theorem gateDef (a : Grades P raw g m) : Definable₂ (GateAt g) := by
  have form : GateAt g = fun k z => ∃ i j x y u v, z = addr i j (pair x y) ∧
      g x = u ∧ g y = v ∧ le u k ∧ le v k ∧ (u = num 0 → v = num 0 → x = y) := by
    funext k z
    apply propext
    constructor
    · rintro ⟨i,j,x,y,rfl,v⟩
      exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,v⟩
    rintro ⟨i,j,x,y,u,v,rfl,rfl,rfl,e⟩
    exact ⟨_,_,_,_,rfl,e⟩
  rw [form]
  unfold Definable₂ addr le
  repeat' first
    | apply app₂ (R := fun x y => g x = y) a.graph
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

variable {B₀ : M} (c : Chain T h H l X) (p : Env.Finite P B₀)
include c p

theorem dpPath {e : Nat} {f i j : (Fin e → M) → M} (a : DT f) (b : DT i) (d : DT j) :
    DP (fun z => Reach c.series (box P) (f z) (i z) (j z)) :=
  app₄ (R := fun i x y (_ : M) => Reach c.series (box P) i x y)
    (f := f) (g := i) (h := j) (l := j) (reachDef c (finite p)) a b d d

theorem stepDef (R : Rows P raw) (b : M) :
    Definable₄ (fun v k z (_ : M) => StepBits c.series P raw k (cell b v k) z) := by
  unfold Definable₄ StepBits Difference Missing Denied Member cell addr S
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
    DP (fun z => StepBits c.series P raw (i z) (cell b (f z) (i z)) (j z)) :=
  app₄ (R := fun v k z (_ : M) => StepBits c.series P raw k (cell b v k) z)
    (f := f) (g := i) (h := j) (l := j) (stepDef c p R b) a d w w

theorem lineDef (R : Rows P raw) (a : Grades P raw g m) (b v i : M) :
    Definable (line c.series P raw g b v i) := by
  unfold Definable line S
  repeat' first
    | apply app₂ (gateDef a)
    | apply dpStep c p R b
    | apply dp_and
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem linesDef (R : Rows P raw) (a : Grades P raw g m) (b : M) :
    Definable₂ (Lines c.series P raw g b) := by
  unfold Definable₂ Lines Closed line S
  repeat' first
    | apply app₂ (gateDef a)
    | apply dpStep c p R b
    | apply dpPath c p
    | apply app₂ (admitsDef c (finite p))
    | apply dp_mark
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
end Assembly
end LTF.TOP3.Command.Relative
