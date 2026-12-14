import LTF.TOP3.ActivationMask

/-! A single use of binary comprehension stores the domain, raw
membership, all relevant actions and all admitted grades. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def line (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (k a y : M) :=
  (k = num 0 ∧ P.ok a y) ∨
  (k = num 1 ∧ ∃ u x, a = pair u x ∧ raw u x y) ∨
  (k = num 2 ∧ ∃ j x, a = pair j x ∧ P.push j x = y) ∨
  (k = num 3 ∧ rank a = y)

def record (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (i y : M) :=
  ∃ k a, i = pair k a ∧ line P raw rank k a y

theorem recordDef (p : Env.Finite P b) (w : Activated P raw rank m) :
    Definable₂ (record P raw rank) := by
  have g := w.grades.graph
  unfold Definable₂ record line
  repeat' first
    | apply p.dpPush
    | apply w.rows.dp
    | apply app₂ p.dom
    | apply app₂ (R := fun x z => rank x = z) g
    | apply dp_and
    | apply dp_or
    | apply dp_ex
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

def size (s b : M) := add (add s (pow (num 2) s)) b

def Written (P : Slots T h M) (raw : M → M → M → Prop) (rank : M → M) (b e : M) :=
  ∀ k a y, lt k (num 4) → lt a (add (size s b) (pair (size s b) (size s b))) →
    lt y (size s b) → (mark e (pair k a) y ↔ line P raw rank k a y)

theorem write (p : Env.Finite P b) (w : Activated P raw rank m) :
    ∃ e, Written P raw rank b e := by
  let r := size s b
  obtain ⟨e,_,g⟩ := square (recordDef p w) (add r (pair (num 4) (add r (pair r r))))
  refine ⟨e,?_⟩
  intro k a y l n z
  rw [g _ _ (lt_of_lt_of_le (pair_lt_pair l n) (le_add_left ..))
    (lt_of_lt_of_le z (le_add_right ..))]
  constructor
  · rintro ⟨u,v,eq,f⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact f
  exact fun f => ⟨_,_,rfl,f⟩

theorem timeBound (s b : M) : le s (size s b) :=
  le_trans (le_add_right _ _) (le_add_right ..)

theorem labelBound (s b : M) : le b (size s b) := le_add_left ..

theorem rowBound (s b : M) : le (pow (num 2) s) (size s b) :=
  le_trans (le_add_left _ _) (le_add_right ..)

theorem Written.dom (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Dom s b e u x ↔ P.ok u x := by
  have spec (l : lt u s) (n : lt x b) : mark e (pair (num 0) u) x ↔ P.ok u x := by
    rw [a _ _ _ (num_lt.mpr (by decide : 0 < 4))
      (lt_of_lt_of_le l (le_trans (timeBound s b) (le_add_right ..)))
      (lt_of_lt_of_le n (labelBound s b))]
    simp [line,num_inj]
  exact ⟨fun ⟨l,n,t⟩ => (spec l n).mp t,fun v =>
    ⟨(g.initial v).1,p.small v,(spec (g.initial v).1 (p.small v)).mpr v⟩⟩

theorem Written.mem (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) (o : P.ok u y) : Mem s b e u x y ↔ raw u x y := by
  have l := (g.initial o).1
  have n := p.small o
  have spec (k : lt x b) : mark e (pair (num 1) (pair u x)) y ↔ raw u x y := by
    rw [a _ _ _ (num_lt.mpr (by decide : 1 < 4)) (lt_of_lt_of_le
      (pair_bound (lt_of_lt_of_le l (timeBound s b))
        (lt_of_lt_of_le k (labelBound s b))) (le_add_left ..))
      (lt_of_lt_of_le n (labelBound s b))]
    simp [line,num_inj]
    constructor
    · rintro ⟨v,z,h,t⟩
      obtain ⟨rfl,rfl⟩ := pair_inj h
      exact t
    exact fun t => ⟨_,_,rfl,t⟩
  constructor
  · exact fun ⟨_,k,_,t⟩ => (spec k).mp t
  intro t
  have k := p.small (g.rows.member o t)
  exact ⟨l,k,n,(spec k).mpr t⟩

#print axioms write
end LTF.TOP3.Command.Heredity.Matrix
