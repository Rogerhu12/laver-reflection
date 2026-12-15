import LTF.CHOICE.CollapseOmegaRegular
import LTF.CHOICE.Collection

/-! A transitive extension has the same internal omega. Its
regularity and finite dependency statements are proved anew there. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {w t n : X}
  (B : Base r) (ind : InductiveSet r t)
  (h : ∀ x, r x w ↔ Arithmetic.Natural r x)

include B ind

theorem initialReady {Y : Type} {s : Y → Y → Prop} {i : X → Y} (J : Initial r s i)
    (D : Base s) (hw : ∀ x, r x w ↔ Arithmetic.Natural r x) :
    (∀ y, s y (i w) ↔ Arithmetic.Natural s y) ∧ Regular s (i w) ∧ BelowDC s (i w) := by
  have q (y) : s y (i w) ↔ Arithmetic.Natural s y := by
    rw [Arithmetic.omegaTrace J B D ind]
    constructor
    · intro m
      obtain ⟨x,rfl⟩ := J.down _ _ m
      exact ⟨x,(hw x).mp ((J.edge _ _).mpr m),rfl⟩
    rintro ⟨x,k,rfl⟩
    exact (J.edge _ _).mp ((hw x).mpr k)
  exact ⟨q,omegaReady D (Arithmetic.sendInductive J ind) q⟩

omit B ind in
theorem checkedReady {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop} (C : P.Context H)
    (S : Base r) (inf : InductiveSet r t) (hw : ∀ x, r x w ↔ Arithmetic.Natural r x) :
    (∀ y, C.mem y (C.check S w) ↔ Arithmetic.Natural C.mem y) ∧
      Regular C.mem (C.check S w) ∧ BelowDC C.mem (C.check S w) :=
  initialReady S inf (C.initial S) (C.base S) hw

theorem readyExists : ∃ u, (∀ x, r x u ↔ Arithmetic.Natural r x) ∧
    Regular r u ∧ BelowDC r u := by
  obtain ⟨u,q⟩ := Arithmetic.omega B ind
  exact ⟨u,q,omegaReady B ind q⟩

#print axioms checkedReady
#print axioms readyExists
end LTF.CHOICE.Collapse
