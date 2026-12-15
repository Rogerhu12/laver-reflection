import LTF.G.Rows

/-! A large event contains a member of the object ultrafilter.
Its predicate need not be definable. Taking complements will
require the actual separating subset of the index set. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

def Large (r : X → X → Prop) (U : X) (P : X → Prop) :=
  ∃ A, r A U ∧ ∀ x, r x A → P x

structure Filter (r : X → X → Prop) (I U : X) : Prop where
  whole : r I U
  sub : ∀ {A x}, r A U → r x A → r x I
  inhabited : ∀ {A}, r A U → ∃ x, r x A
  meet : ∀ {A B}, r A U → r B U → Large r U (fun x => r x A ∧ r x B)
  decide : ∀ A, (∀ x, r x A → r x I) → r A U ∨ Large r U (fun x => ¬ r x A)

variable {P Q R : X → Prop}

theorem Large.mono (p : Large r U P) (h : ∀ x, P x → Q x) : Large r U Q := by
  obtain ⟨A,a,s⟩ := p
  exact ⟨A,a,fun x t => h x (s x t)⟩

theorem Large.both (p : Large r U P) (q : Large r U Q) (F : Filter r I U) :
    Large r U (fun x => P x ∧ Q x) := by
  obtain ⟨A,a,m⟩ := p
  obtain ⟨B,b,n⟩ := q
  exact (F.meet a b).mono (fun x t => ⟨m x t.1,n x t.2⟩)

theorem Large.witness (p : Large r U P) (F : Filter r I U) : ∃ x, r x I ∧ P x := by
  obtain ⟨A,a,m⟩ := p
  obtain ⟨x,t⟩ := F.inhabited a
  exact ⟨x,F.sub a t,m x t⟩

theorem Large.cut (p : Large r U P) (F : Filter r I U)
    (h : ∀ x, r x I → P x → Q x) : Large r U Q := by
  obtain ⟨A,a,m⟩ := p
  exact ⟨A,a,fun x t => h x (F.sub a t) (m x t)⟩

theorem Large.clash (p : Large r U P) (q : Large r U Q) (F : Filter r I U)
    (h : ∀ x, r x I → P x → Q x → False) : False := by
  obtain ⟨x,i,p,q⟩ := (p.both q F).witness F
  exact h x i p q

namespace Filter
variable (F : Filter r I U)
include F

theorem every (h : ∀ x, r x I → P x) : Large r U P := ⟨I,F.whole,h⟩

theorem alternative (s : Row r (fun x => r x I ∧ P x)) :
    Large r U P ∨ Large r U (fun x => ¬ P x) := by
  obtain ⟨A,a⟩ := s
  rcases F.decide A (fun x h => ((a x).mp h).1) with t|t
  · exact .inl ⟨A,t,fun x h => ((a x).mp h).2⟩
  exact .inr (t.cut F (fun x h n p => n ((a x).mpr ⟨h,p⟩)))

theorem notLarge (s : Row r (fun x => r x I ∧ P x)) (n : ¬ Large r U P) :
    Large r U (fun x => ¬ P x) := (F.alternative s).resolve_left n

theorem byContradiction (s : Row r (fun x => r x I ∧ P x))
    (h : Large r U (fun x => ¬ P x) → False) : Large r U P :=
  (F.alternative s).resolve_right h

end Filter
#print axioms Large.witness
#print axioms Filter.alternative
end LTF.HUGE.Standard.Collapse
