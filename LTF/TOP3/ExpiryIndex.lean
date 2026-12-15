import LTF.TOP3.ExpiryStep
import LTF.TOP3.ActivationQuant

/-! Use the same three tables for slots, action and membership.
The fourth table ranges over all the grades constructed so far. -/
namespace LTF.TOP3.Command.Heredity.LayerCode
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}
open Matrix
variable {r : M}

abbrev Core (P : Slots T h M) (raw : M → M → M → Prop) (b e : M) :=
  Matrix.Written P raw (fun _ => num 0) b e

def Indexed (P : Slots T h M) (rank : M → M) (m r : M) :=
  ∀ ⦃u x⦄, P.ok u x → get (S m) r x = rank x

theorem indexExists (p : Env.Finite P b) (g : Grades P raw rank m) :
    ∃ r, Indexed P rank m r := by
  obtain ⟨r,_,tab⟩ := square g.graph (add b (S m))
  refine ⟨r,?_⟩
  intro u x o
  have eq (y : M) (k : lt y (S m)) : mark r x y ↔ rank x = y :=
    tab x y (lt_of_lt_of_le (p.small o) (le_add_right ..))
      (lt_of_lt_of_le k (le_add_left ..))
  have l := lt_succ.mpr (g.bound o)
  exact getOnly ⟨l,(eq _ l).mpr rfl,fun y t => (eq _ t).mp⟩

def Grading (T : Table s t) (h m b e r : M) :=
  (∀ u x z, Dom s b e u x → get (S m) r x = z → le z m) ∧
  (∀ u x j v y z, Dom s b e u x → Row T h j → ActionAt T j u v → lt v s →
    act b e j x = y → get (S m) r x = z → get (S m) r y = z) ∧
  (∀ u x y i k, Dom s b e u y → Mem s b e u x y →
    get (S m) r x = i → get (S m) r y = k →
    (lt (num 0) k → lt i k) ∧ (k = num 0 → i = num 0))

def Origin (T : Table s t) (h m b e r : M) :=
  (∀ u x, Dom s b e u x ∧ get (S m) r x = num 0 ↔ Names.Ok s u x) ∧
  (∀ u x j v y, Names.Ok s u x → Row T h j → ActionAt T j u v → lt v s →
    Names.push s t j x = y → act b e j x = y) ∧
  (∀ u y, Names.Ok s u y → ∀ x, Mem s b e u x y ↔ ground s u x y) ∧
  (∀ u y k, Dom s b e u y → get (S m) r y = k → lt (num 0) k →
    ∃ t, lt t u ∧ ∀ v x, Dom s b e v y → Mem s b e v x y → Dom s b e t x)

theorem levels (p : Env.Finite P b) (a : Core P raw b e)
    (g : Graded P raw rank m) (i : Indexed P rank m r) : Grading T h m b e r := by
  have w := g.context
  refine ⟨?_,?_,?_⟩
  · rintro u x _ o rfl
    have v := (a.dom p w).mp o
    rw [i v]
    exact g.grades.bound v
  · rintro u x j _ _ _ o row ⟨_,rfl⟩ l rfl rfl
    have v := (a.dom p w).mp o
    rw [a.move p v row l,i (P.valid v row l),i v]
    exact g.grades.stable v row l
  rintro u x y _ _ o t rfl rfl
  have v := (a.dom p w).mp o
  have edge := (a.mem p w v).mp t
  rw [i (w.rows.member v edge),i v]
  exact ⟨g.grades.down v edge,g.grades.base v edge⟩

theorem origin (p : Env.Finite P b) (a : Core P raw b e)
    (g : Graded P raw rank m) (i : Indexed P rank m r) : Origin T h m b e r := by
  have w := g.context
  refine ⟨?_,?_,?_,?_⟩
  · intro u x
    rw [a.dom p w,← g.base.first]
    exact ⟨fun ⟨v,l⟩ => ⟨v,(i v).symm.trans l⟩,fun ⟨v,l⟩ => ⟨v,(i v).trans l⟩⟩
  · rintro u x j _ _ v row ⟨_,rfl⟩ l rfl
    exact (a.move p (g.base.first.mpr v).1 row l).trans (g.base.step v row l)
  · intro u y v x
    exact (a.mem p w (g.base.first.mpr v).1).trans (g.base.entry v x)
  rintro u y _ o rfl l
  have oy := (a.dom p w).mp o
  rw [i oy] at l
  obtain ⟨v,k,t⟩ := g.finiteSupport oy l
  refine ⟨v,k,?_⟩
  intro j x h f
  have ox := (a.dom p w).mp h
  exact (a.dom p w).mpr (t j x ox ((a.mem p w ox).mp f))

#print axioms origin
end LTF.TOP3.Command.Heredity.LayerCode