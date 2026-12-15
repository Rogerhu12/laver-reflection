import LTF.TOP3.SeparationTrack

/-! Restore the original value of the output variable. A formula
unaffected by that variable has the same positive sign before and
after this change. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (holds)
variable {M : Type} [Ops M] [IsPA M] {s t h H l X d b i j k q x y n a v r c : M}
  {T : Table s t} {P : Slots T h M} {p : Env.Finite P b} {L : Series T h H l}
  {raw : M → M → M → Prop}
variable {w u z : Point L (Env.slots p d)}

def Available (g : Env.Finite P b) (raw : M → M → M → Prop)
    (A : Prefix (Env.slots g d) r) (F : M → M) (H a n e y : M) :=
  P.ok (S (F H)) y ∧
  ∀ (j : M) (G : M → M), Row T h j → Edge T h H (image T j F) G →
    le (T.action j (S (F H))) (G (num 0)) →
    P.ok (G (num 0)) (P.push j y) ∧
    ∀ f x, Env.Good P d b (G (num 0)) f →
      Env.Off d b n ((Env.slots g d).push j e) f → Env.At d b f n x →
      (raw (G (num 0)) x (P.push j y) → raw (G (num 0)) x (P.push j a) ∧ A.holds f G) ∧
      (raw (G (num 0)) x (P.push j a) → A.holds f G → Reply P raw G x (P.push j y))

theorem Select.available {A : Prefix (Env.slots p d) r} {F : M → M} {e : M}
    (g : Select p raw A F H a n e y) : Available p raw A F H a n e y :=
  ⟨g.1,fun j G row edge _ => g.2 j G row edge⟩

theorem restore (g : Following w y k n u j) (t : Env.At d b u.arg n x) :
    ∃ z : Point L (Env.slots p d), (Env.edit p d).under k z u ∧
      Env.Off d b n ((Env.slots p d).push j w.arg) z.arg ∧ Env.At d b z.arg n x := by
  have first := g.edge.src.bound (zero_le _)
  have low := g.edge.before (zero_le _) (zero_le _)
  have a := (Env.slots p d).extend ((Env.slots p d).valid w.valid g.row first)
    (le_of_lt low) (u.front.bound (zero_le _))
  obtain ⟨f,v,r,m⟩ := Env.install p a t.1 (Env.Good.ok u.valid t)
  refine ⟨⟨u.col,u.time,f,u.bound,u.src,u.front,v⟩,⟨rfl,rfl,?_⟩,r,m⟩
  change Env.Off d b k f u.arg
  intro i ne z
  have common (l : lt i d) : ∃ x, Env.At d b f i x ∧ Env.At d b u.arg i x := by
    by_cases h : i = n
    · subst i
      exact ⟨x,m,t⟩
    obtain ⟨a,q⟩ := Env.Good.get w.valid l
    exact ⟨_,(r i h _).mp (Env.moved p w.valid g.row first q),g.kept i ne h a q⟩
  constructor
  · intro t
    obtain ⟨x,l,b⟩ := common t.1
    rw [v.unique t l]
    exact b
  intro t
  obtain ⟨x,l,b⟩ := common t.1
  rw [Env.Good.unique u.valid t b]
  exact l

theorem Following.check {A : Prefix (Env.slots p d) r}
    (g : Following w y k n u j) (t : Env.At d b u.arg n x)
    (sel : Available p raw A w.col H a n w.arg y)
    (same : ∀ ⦃u z : Point L (Env.slots p d)⦄, (Env.edit p d).under k u z →
      (A.holds u.arg u.col ↔ A.holds z.arg z.col)) :
    (raw (u.col (num 0)) x (P.push j y) →
      raw (u.col (num 0)) x (P.push j a) ∧ A.holds u.arg u.col) ∧
    (raw (u.col (num 0)) x (P.push j a) → A.holds u.arg u.col →
      Reply P raw u.col x (P.push j y)) := by
  obtain ⟨z,edit,off,atX⟩ := restore g t
  have read := (sel.2 j u.col g.row g.edge g.fits).2
  have v := z.valid
  rw [edit.2.1] at v
  have yes : A.holds z.arg u.col ↔ A.holds u.arg u.col := by
    have e := same edit
    rw [edit.2.1] at e
    exact e
  obtain ⟨a,b⟩ := read z.arg x v off atX
  exact ⟨fun m => ⟨(a m).1,yes.mp (a m).2⟩,fun m t => b m (yes.mpr t)⟩

theorem reflectOff {hi : lt d H} (f : Unchanged (Test.top (Point.frame L (Env.slots p d)))
    ((Env.edit p d).under k) (tests L (Env.slots p d) v (d := d) hi c))
    (e : (Env.edit p d).under k u z) :
    (tests L (Env.slots p d) v hi c).pos u ↔ (tests L (Env.slots p d) v hi c).pos z :=
  ⟨f trivial e trivial,f trivial ⟨e.1.symm,e.2.1.symm,Env.Off.symm e.2.2⟩ trivial⟩

#print axioms Following.check
end LTF.TOP3.Command.Heredity
