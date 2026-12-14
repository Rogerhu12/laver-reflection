import LTF.TOP3.ActivationBase

/-! Four parts of a finite structure in a single internal bit table.
The operation and grade are decoded as total functions. No assertion
is made about a decoded function on unused inputs. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def Dom (s b e u x : M) :=
  lt u s ∧ lt x b ∧ mark e (pair (num 0) u) x

def Mem (s b e u x y : M) :=
  lt u s ∧ lt x b ∧ lt y b ∧ mark e (pair (num 1) (pair u x)) y

def Only (b e i x : M) := lt x b ∧ mark e i x ∧ ∀ y, lt y b → mark e i y → x = y

noncomputable def get (b e i : M) :=
  open Classical in if h : ∃ x, Only b e i x then Classical.choose h else num 0

theorem getOnly (h : Only b e i x) : get b e i = x := by
  have p : ∃ z, Only b e i z := ⟨x,h⟩
  rw [get,dif_pos p]
  exact (Classical.choose_spec p).2.2 x h.1 h.2.1

theorem getDef : Definable₄ (fun b e i x : M => get b e i = x) := by
  have eq (b e i x : M) : get b e i = x ↔
      Only b e i x ∨ (¬ ∃ y, Only b e i y) ∧ num 0 = x := by
    constructor
    · rintro rfl
      by_cases h : ∃ y, Only b e i y
      · left
        rw [get,dif_pos h]
        exact Classical.choose_spec h
      exact .inr ⟨h,by rw [get,dif_neg h]⟩
    rintro (a|⟨a,h⟩)
    · exact getOnly a
    rwa [get,dif_neg a]
  unfold Definable₄
  simp only [eq]
  unfold Only
  repeat' first
    | apply dp_mark
    | apply dp_and
    | apply dp_or
    | apply dp_not
    | apply dp_ex
    | apply dp_all
    | apply dp_imp
    | apply dp_eq
    | apply dp_lt
    | apply dt_var
    | apply dt_const

noncomputable def act (b e j x : M) := get b e (pair (num 2) (pair j x))
noncomputable def level (s e x : M) := get s e (pair (num 3) x)

variable {N : Nat} {A B C D E : (Fin N → M) → M}

theorem dpDom (p : DT A) (q : DT B) (r : DT C) (z : DT D) :
    DP (fun t => Dom s (A t) (B t) (C t) (D t)) :=
  dp_and (dp_lt r (dt_const s))
    (dp_and (dp_lt z p) (dp_mark q (dt_pair (dt_const _) r) z))

theorem dpMem (p : DT A) (q : DT B) (r : DT C) (z : DT D) (o : DT E) :
    DP (fun t => Mem s (A t) (B t) (C t) (D t) (E t)) :=
  dp_and (dp_lt r (dt_const s)) (dp_and (dp_lt z p)
    (dp_and (dp_lt o p) (dp_mark q (dt_pair (dt_const _) (dt_pair r z)) o)))

theorem dpAct (p : DT A) (q : DT B) (r : DT C) (z : DT D) (o : DT E) :
    DP (fun t => act (A t) (B t) (C t) (D t) = E t) :=
  app₄ (R := fun b e i x => get b e i = x) getDef p q (dt_pair (dt_const _) (dt_pair r z)) o

theorem dpLevel (p : DT A) (q : DT B) (r : DT C) :
    DP (fun t => level s (A t) (B t) = C t) :=
  app₄ (R := fun b e i x => get b e i = x) getDef
    (dt_const s) p (dt_pair (dt_const _) q) r

#print axioms dpAct
end LTF.TOP3.Command.Heredity.Matrix
