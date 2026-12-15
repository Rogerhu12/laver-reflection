import LTF.TOP3.ActivationEdges

/-! The two bounds on each admitted grade are the number of layers
constructed so far and the current activation height. -/
namespace LTF.TOP3.Command.Heredity.Matrix
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

variable {rank : M → M} {p : Env.Finite P b} {J : M → M → Prop} {m U n : M}
variable {e a c : M}

def Levels (T : Table s t) (h m b e : M) :=
  (∀ u x r, Dom s b e u x → level s e x = r → le r m ∧ le r u) ∧
  (∀ u x j v y r, Dom s b e u x → Row T h j → ActionAt T j u v → lt v s →
    act b e j x = y → level s e x = r → level s e y = r) ∧
  (∀ u x y r t, Dom s b e u y → Mem s b e u x y → level s e x = r → level s e y = t →
    (lt (num 0) t → lt r t) ∧ (t = num 0 → r = num 0))

def Base (T : Table s t) (h b e : M) :=
  (∀ u x, Dom s b e u x ∧ level s e x = num 0 ↔ Names.Ok s u x) ∧
  (∀ u x j v y, Names.Ok s u x → Row T h j → ActionAt T j u v → lt v s →
    Names.push s t j x = y → act b e j x = y) ∧
  (∀ u y, Names.Ok s u y → ∀ x, Mem s b e u x y ↔ ground s u x y)

theorem Written.levels (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) : Levels T h m b e := by
  refine ⟨?_,?_,?_⟩
  · rintro u x _ o rfl
    have v := (a.dom p g).mp o
    rw [a.levelAt p g v]
    exact ⟨g.grades.bound v,(g.initial v).2⟩
  · rintro u x j _ _ _ o w ⟨_,rfl⟩ l rfl rfl
    have v := (a.dom p g).mp o
    rw [a.move p v w l,a.levelAt p g (P.valid v w l),a.levelAt p g v]
    exact g.grades.stable v w l
  rintro u x y _ _ o r rfl rfl
  have v := (a.dom p g).mp o
  have edge := (a.mem p g v).mp r
  rw [a.levelAt p g (g.rows.member v edge),a.levelAt p g v]
  exact ⟨g.grades.down v edge,g.grades.base v edge⟩

theorem Written.base (a : Written P raw rank b e) (p : Env.Finite P b)
    (g : Activated P raw rank m) (o : Original P raw rank) : Base T h b e := by
  refine ⟨?_,?_,?_⟩
  · intro u x
    rw [a.dom p g,← o.first]
    exact ⟨fun ⟨v,l⟩ => ⟨v,(a.levelAt p g v).symm.trans l⟩,
      fun ⟨v,l⟩ => ⟨v,(a.levelAt p g v).trans l⟩⟩
  · rintro u x j _ _ v w ⟨_,rfl⟩ l rfl
    exact (a.move p (o.first.mpr v).1 w l).trans (o.step v w l)
  intro u y v x
  exact (a.mem p g (o.first.mpr v).1).trans (o.entry v x)

theorem decodedGrades (a : Domain T h b e) (f : Levels T h m b e) :
    Grades (slots a) (Mem s b e) (level s e) m where
  graph := dpLevel (dt_const _) (dt_var 0) (dt_var 1)
  bound := fun o => (f.1 _ _ _ o rfl).1
  stable := fun o w l => f.2.1 _ _ _ _ _ _ o w ⟨w.small,rfl⟩ l rfl rfl
  down := fun o r => (f.2.2 _ _ _ _ _ o r rfl rfl).1
  base := fun o r => (f.2.2 _ _ _ _ _ o r rfl rfl).2

theorem decodedBase (a : Domain T h b e) (f : Base T h b e) :
    Original (slots a) (Mem s b e) (level s e) where
  first := by intro u x; exact f.1 u x
  step := fun o w l => f.2.1 _ _ _ _ _ o w ⟨w.small,rfl⟩ l rfl
  entry := fun o => f.2.2 _ _ o

#print axioms decodedGrades
end LTF.TOP3.Command.Heredity.Matrix
