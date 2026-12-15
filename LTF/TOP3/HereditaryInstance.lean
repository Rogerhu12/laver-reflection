import LTF.TOP3.HereditarySeparate
import LTF.TOP3.HereditaryGrade

/-! The concrete enlarged domain with one internal truth table.
The table quantifies over the very domain in which it produces
the filter codes. Equality here still means literal identity. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}
variable {H l X n a r R f e m : M} {F G : M → M} {p : Env.Finite P b}

variable {pos : lt (num 0) h}
noncomputable abbrev mixed (T : Table s t) (pos : lt (num 0) h) :=
  layer (Names.finite T pos) (num 0)
noncomputable abbrev size (T : Table s t) (pos : lt (num 0) h) :=
  after s (Names.cap T pos)
theorem bounded (T : Table s t) (pos : lt (num 0) h) :
    Env.Finite (mixed T pos) (size T pos) :=
  finite _ _
abbrev relation (T : Table s t) (pos : lt (num 0) h) :=
  members (Names.finite T pos) (ground s)

theorem graph (T : Table s t) (pos : lt (num 0) h) :
    Env.Membership (mixed T pos) (relation T pos) := by
  have f := rows (Names.finite T pos) (num 0) (groundRows T pos)
  exact ⟨f.graph,fun _ g w z m => f.move g w z m⟩

abbrev Assign (c : Chain T h H l X) (pos : lt (num 0) h) (m : M) :=
  Point c.series (Env.slots (bounded T pos) m)

theorem provide (c : Chain T h H l X) (pos : lt (num 0) h)
    (hi : lt m H) (mark : le (num 2) m) :
    ∃ v, Good c.series (Env.edit (bounded T pos) m)
      (Env.atom c.series m (size T pos) (relation T pos)) v m ∧
      Logic m (Test.top (Point.frame c.series (Env.slots (bounded T pos) m)))
        (tests c.series (Env.slots (bounded T pos) m) v hi) (Env.edit (bounded T pos) m).under ∧
      ∀ w z : Assign c pos m, Point.Step (num 1) w z →
        ∀ a, (mixed T pos).ok (w.col (num 0)) a →
        ∀ n, lt n m → ∀ k, ∀ hk : lt k m, ∃ y,
          Select (bounded T pos) (relation T pos)
            (hull c.series (Env.slots (bounded T pos) m) (le_of_lt (affordable hi hk)) (Pos v k))
            w.col H a n w.arg y ∧
          ∃ u : Assign c pos m, (Env.edit (bounded T pos) m).under n z u ∧
            Env.At m (size T pos) u.arg n y := by
  obtain ⟨v,g,logic⟩ := Env.tables c (bounded T pos) (graph T pos) hi
  refine ⟨v,g,logic,?_⟩
  intro w z step a o n l k hk
  have h := Point.forward step zero_lt_one
  have low := succ_le_of_lt h.sep
  have sm := h.dst.bound (zero_le _)
  have last := lt_of_le_of_lt low sm
  obtain ⟨y,test⟩ := tapeSelect (p := Names.finite T pos) (d := num 0) (u := c)
    w (groundRows T pos) (groundInherited T pos) (Names.localSlots T pos)
    o n (zero_le _) last g hi mark k hk
  have valid : (mixed T pos).ok (z.col (num 0)) y :=
    (mixed T pos).extend test.1 low sm
  obtain ⟨f,valf,off,atY⟩ := Env.install (bounded T pos) z.valid l valid
  exact ⟨y,test,⟨z.col,z.time,f,z.bound,z.src,z.front,valf⟩,⟨rfl,rfl,off⟩,atY⟩

#print axioms provide
end LTF.TOP3.Command.Heredity
