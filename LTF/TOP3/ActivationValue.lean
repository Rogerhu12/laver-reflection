import LTF.TOP3.ActivationWrite

/-! Computation rules for the two total functions on the rows of
the checked table and the names admitted by the domain. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

theorem Written.value (a : Written P raw rank b e)
    (l : lt j (pow (num 2) s)) (k : lt x b) (n : lt (P.push j x) b) :
    act b e j x = P.push j x := by
  have spec (y : M) (r : lt y b) : mark e (pair (num 2) (pair j x)) y ↔ P.push j x = y := by
    rw [a _ _ _ (num_lt.mpr (by decide : 2 < 4)) (lt_of_lt_of_le
      (pair_bound (lt_of_lt_of_le l (rowBound s b))
        (lt_of_lt_of_le k (labelBound s b))) (le_add_left ..))
      (lt_of_lt_of_le r (labelBound s b))]
    simp [line,num_inj]
    constructor
    · rintro ⟨v,z,h,t⟩
      obtain ⟨rfl,rfl⟩ := pair_inj h
      exact t
    exact fun t => ⟨_,_,rfl,t⟩
  exact getOnly ⟨n,(spec _ n).mpr rfl,fun y r => (spec y r).mp⟩

theorem Written.levelAt (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) (o : P.ok u x) : level s e x = rank x := by
  have l := lt_of_le_of_lt (g.initial o).2 (g.initial o).1
  have spec (y : M) (r : lt y s) : mark e (pair (num 3) x) y ↔ rank x = y := by
    rw [a _ _ _ (num_lt.mpr (by decide : 3 < 4))
      (lt_of_lt_of_le (p.small o) (le_trans (labelBound s b) (le_add_right ..)))
      (lt_of_lt_of_le r (timeBound s b))]
    simp [line,num_inj]
  exact getOnly ⟨l,(spec _ l).mpr rfl,fun y r => (spec y r).mp⟩

theorem Written.move (a : Written P raw rank b e) (p : Env.Finite P b)
    (o : P.ok u x) (r : Row T h j) (l : lt (T.action j u) s) :
    act b e j x = P.push j x :=
  a.value r.small (p.small o) (p.small (P.valid o r l))

theorem Written.still (a : Written P raw rank b e) (p : Env.Finite P b)
    (o : P.ok u x) (r : Row T u j) : act b e j x = x :=
  (a.value r.small (p.small o) (by rw [P.fixed o r]; exact p.small o)).trans (P.fixed o r)

#print axioms Written.move
end LTF.TOP3.Command.Heredity.Matrix
