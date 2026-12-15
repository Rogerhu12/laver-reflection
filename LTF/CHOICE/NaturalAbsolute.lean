import LTF.CHOICE.Scope
import LTF.CHOICE.Finite

/-! Internal omega is unchanged under a transitive embedding. For the
upward direction use a minimal missing member on the target side. In
particular a new inductive set need not have an old name. -/
namespace LTF.CHOICE.Arithmetic
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} (J : Initial r s i) {x y t : X}

include J

theorem sendEmpty (h : EmptyAt r x) : EmptyAt s (i x) := by
  intro z e
  obtain ⟨a,rfl⟩ := J.down _ _ e
  exact h _ ((J.edge _ _).mpr e)

theorem sendNext (h : Next r x y) : Next s (i x) (i y) := by
  intro z
  constructor
  · intro v
    obtain ⟨a,rfl⟩ := J.down _ _ v
    exact ((h a).mp ((J.edge _ _).mpr v)).imp (J.edge a x).mp (congrArg i)
  rintro (e|rfl)
  · obtain ⟨a,rfl⟩ := J.down _ _ e
    exact (J.edge _ _).mp ((h _).mpr (.inl ((J.edge _ _).mpr e)))
  exact (J.edge _ _).mp ((h _).mpr (.inr rfl))

theorem sendInductive (d : InductiveSet r t) : InductiveSet s (i t) := by
  obtain ⟨⟨a,e,h⟩,k⟩ := d
  refine ⟨⟨i a,(J.edge _ _).mp e,sendEmpty J h⟩,?_⟩
  intro z m
  obtain ⟨u,rfl⟩ := J.down _ _ m
  obtain ⟨v,l,n⟩ := k _ ((J.edge _ _).mpr m)
  exact ⟨i v,(J.edge _ _).mp l,sendNext J n⟩

theorem pullNatural (ind : InductiveSet r t) {v : Y} (h : Natural s v) :
    ∃ a, Natural r a ∧ i a = v := by
  obtain ⟨a,rfl⟩ := J.down _ _ (h _ (sendInductive J ind))
  exact ⟨a,fun u k => (J.edge _ _).mpr (h _ (sendInductive J k)),rfl⟩

theorem sendNatural (B : Base r) (D : Base s) (ind : InductiveSet r t)
    (n : Natural r x) : Natural s (i x) := by
  intro u l
  apply Classical.byContradiction
  intro no
  let Q := fun z => (z = i x ∨ s z (i x)) ∧ ¬ s z u
  have d : TypedPure s id Q :=
    .both (.either (.eq .root (.param _)) (.mem .root (.param _))) (.neg (.mem .root (.param _)))
  obtain ⟨z,⟨e,k⟩,m⟩ := D.rows.minimum (D.sep _ d) (foundedW D.foundation (i x)) ⟨.inl rfl,no⟩
  have old : ∃ a, (a = x ∨ r a x) ∧ i a = z := by
    rcases e with e|e
    · exact ⟨x,.inl rfl,e.symm⟩
    obtain ⟨a,rfl⟩ := J.down _ _ e
    exact ⟨a,.inr ((J.edge _ _).mpr e),rfl⟩
  obtain ⟨a,b,rfl⟩ := old
  have na : Natural r a := b.elim (fun e => e.symm ▸ n) (below B ind n)
  apply k
  rcases peel B ind na with h|⟨c,g,h⟩
  · exact zero D (sendEmpty J h) _ l
  have ic : s (i c) u := by
    apply Classical.byContradiction
    intro bad
    have cx : r c x := by
      rcases b with e|e
      · rwa [e] at g
      exact closed B ind n a e c g
    exact m _ ((J.edge _ _).mp g) ⟨.inr ((J.edge _ _).mp cx),bad⟩
  obtain ⟨v,hv,o⟩ := l.2 _ ic
  rw [D.ext (i a) v (fun t => (sendNext J h t).trans (o t).symm)]
  exact hv

theorem omegaTrace (B : Base r) (D : Base s) (ind : InductiveSet r t) (v : Y) :
    Natural s v ↔ ∃ a, Natural r a ∧ i a = v := by
  refine ⟨pullNatural J ind,?_⟩
  rintro ⟨a,h,rfl⟩
  exact sendNatural J B D ind h

#print axioms omegaTrace
end LTF.CHOICE.Arithmetic
