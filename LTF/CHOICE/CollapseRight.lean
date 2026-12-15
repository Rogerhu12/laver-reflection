import LTF.CHOICE.CollapseMove
import LTF.CHOICE.CollapseRestrict

/-! A big collapse has two uses. Its columns order the ranges
of small-side rules, and the graph on their names lifts to a
graph on their values. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d K L v : X} {a δ A : Y}
  {inc move : Y → C.Universe}

/-- Data required of the ground names of one small-side set. -/
def RangeNames (C : P.Context H) (s : Y → Y → Prop) (inc move : Y → C.Universe)
    (d v L : X) (A : Y) :=
  ∃ U j f, r j v ∧
    (∀ y, r y U → ∀ i k, r i d → OP r i j k → Reads r L k y) ∧
    (∀ x, s x A → ∃ u w, r u U ∧ Reads r f u w ∧ C.eval u = inc x) ∧
    ∀ u w, Reads r f u w → ∀ x, s x A → C.eval u = inc x → C.eval w = move x

theorem bigSide (h : Presents r d K L P) (reg : Regular r d)
    (keys : Product r d v K) (left : SmallSide s a δ)
    (j : Shift s C.mem inc move a δ) (same : inc a = C.check B d)
    (short : Recovers s C.mem inc a) (names : C.RangeNames s inc move d v L A) :
    Columns C.mem (inc a) (inc A) ∧ Passage s C.mem inc move a A := by
  obtain ⟨U,b,f,mb,allowed,total,image⟩ := names
  constructor
  · rw [same]
    apply C.namedColumn B (C.collapsedColumn B h reg keys mb allowed)
    intro y my
    obtain ⟨x,mx,rfl⟩ := (initialTrace j.initial A y).mp my
    obtain ⟨u,_,mu,_,eq⟩ := total x mx
    exact ⟨u,mu,eq⟩
  apply j.passage left short
  refine C.restrictImage B.toSets j.initial (fun x => j.edge x A) (f := f) ?_ image
  intro x mx
  obtain ⟨u,w,_,e,q⟩ := total x mx
  exact ⟨u,w,e,q⟩

theorem collapseJump (h : Presents r d K L P) (reg : Regular r d)
    (keys : Product r d v K) (S : Sets s) (left : SmallSide s a δ)
    (j : Shift s C.mem inc move a δ) (same : inc a = C.check B d)
    (short : Recovers s C.mem inc a) (names : ∀ A, C.RangeNames s inc move d v L A) :
    Regular s δ ∧ BelowDC s δ := by
  have b (A) := C.bigSide B h reg keys left j same short (names A)
  exact localJump S (LTF.CHOICE.Poset.sets C B.toSets) (j.critical left) left.below
    (initialOrdinal j.initial a (left.limit.1.down left.below)) left.short left.collapsed
    (fun A => (b A).1) (fun A => (b A).2) j.reflect

#print axioms collapseJump
end LTF.CHOICE.Poset.Context
