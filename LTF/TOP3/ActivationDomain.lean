import LTF.TOP3.ActivationValue

/-! A first-order checklist for an action. ChainRow refers to actual
actions, so it works with any representative of a composite. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def Frozen (T : Table s t) (u j : M) :=
  lt j (pow (num 2) s) ∧ ∀ i, lt i u → ActionAt T j i i

theorem frozen_iff : Frozen T u j ↔ Row T u j :=
  ⟨fun v => ⟨v.1,fun i h => (v.2 i h).2⟩,fun r => ⟨r.small,fun i h => ⟨r.small,r.fix i h⟩⟩⟩

def Basic (T : Table s t) (h b e : M) :=
  (∀ u v x, Dom s b e u x → le u v → lt v s → Dom s b e v x) ∧
  (∀ u x j v y, Dom s b e u x → Row T h j → ActionAt T j u v → lt v s →
    act b e j x = y → Dom s b e v y) ∧
  (∀ u x j, Dom s b e u x → Frozen T u j → act b e j x = x)

def Covariant (T : Table s t) (h b e : M) :=
  (∀ u x j q k v y z, Dom s b e u x → Relative.ChainRow T h j q k →
    ActionAt T k u v → lt v s → act b e q x = y → act b e k x = z → act b e j y = z) ∧
  (∀ u x j k v y, Dom s b e u x → Row T h j → Row T h k →
    ActionAt T j u v → lt v s →
    (∀ i, le i u → ∃ a, ActionAt T j i a ∧ ActionAt T k i a) →
    act b e k x = y → act b e j x = y)

def Domain (T : Table s t) (h b e : M) := Basic T h b e ∧ Covariant T h b e

theorem Written.domain (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Domain T h b e := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro u v x o l t
    exact (a.dom p g).mpr (P.extend ((a.dom p g).mp o) l t)
  · rintro u x j _ _ o r ⟨_,rfl⟩ l rfl
    have v := (a.dom p g).mp o
    rw [a.move p v r l]
    exact (a.dom p g).mpr (P.valid v r l)
  · intro u x j o r
    exact a.still p ((a.dom p g).mp o) (frozen_iff.mp r)
  · rintro u x j q k _ _ _ o ⟨r,w,v,t⟩ ⟨_,rfl⟩ l rfl rfl
    have xok := (a.dom p g).mp o
    have f := l
    rw [t] at f
    have z := lt_of_le_of_lt (T.act_ge (T.action_bound q u) j) f
    rw [a.move p xok w z,a.move p xok v l,a.move p (P.valid xok w z) r f]
    obtain ⟨k',c⟩ := compose T j q
    have eq (i : M) : T.action k i = T.action k' i := (t i).trans (c.action i).symm
    rw [g.localAct.congr xok v (c.row r w) l (fun i _ => eq i)]
    exact P.mul xok r w c (by rw [← eq]; exact l)
  · rintro u x j k _ _ o r w ⟨_,rfl⟩ l t rfl
    have xok := (a.dom p g).mp o
    have eq (i : M) (hi : le i u) : T.action j i = T.action k i := by
      obtain ⟨_,⟨_,f⟩,_,n⟩ := t i hi
      exact f.trans n.symm
    rw [a.move p xok r l,a.move p xok w (by rw [← eq u (le_refl _)]; exact l)]
    exact g.localAct.congr xok r w l eq

noncomputable def slots (a : Domain T h b e) : Slots T h M where
  ok := Dom s b e
  push := act b e
  extend := fun o l t => a.1.1 _ _ _ o l t
  valid := fun o r l => a.1.2.1 _ _ _ _ _ o r ⟨r.small,rfl⟩ l rfl
  unit := fun o => a.1.2.2 _ _ _ o (frozen_iff.mpr (Row.zero T (le_of_lt o.1)))
  mul := fun o r w c l => a.2.1 _ _ _ _ _ _ _ _ o (Relative.chainRow r w c)
    ⟨c.small,rfl⟩ l rfl rfl
  fixed := fun o r => a.1.2.2 _ _ _ o (frozen_iff.mpr r)

theorem finite (a : Domain T h b e) : Env.Finite (slots a) b :=
  ⟨fun o => o.2.1,dpDom (dt_const b) (dt_const e) (dt_var 0) (dt_var 1),
    dpAct (dt_const b) (dt_const e) (dt_var 0) (dt_var 1) (dt_var 2)⟩

theorem loc (a : Domain T h b e) : Relative.Local (slots a) := by
  constructor
  intro u x j k o r w l m
  exact a.2.2 _ _ _ _ _ _ o r w ⟨r.small,rfl⟩ l
    (fun i hi => ⟨_,⟨r.small,m i hi⟩,w.small,rfl⟩) rfl

#print axioms slots
end LTF.TOP3.Command.Heredity.Matrix
