import LTF.HUGE.Seed.Context

/-! Boolean operations and equality use only the two graph values at hand. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {P Q R S : Γ → Prop}
namespace Parallel

theorem adjust (d : Parallel A P Q) (left : ∀ a, A.left a → (P a ↔ R a))
    (right : ∀ b, A.right b → (Q b ↔ S b)) : Parallel A R S where
  transfer := fun h => (left _ (A.low h)).symm.trans ((d.transfer h).trans (right _ (A.high h)))
  formula := by
    intro D inst f h
    have eq : (fun t => Q (f t)) = (fun t => S (f t)) :=
      funext fun t => propext (right _ (A.valid h t))
    rw [← eq]
    exact d.formula h

theorem congr (d : Parallel A P Q) (left : ∀ a, P a ↔ R a)
    (right : ∀ b, Q b ↔ S b) : Parallel A R S :=
  d.adjust (fun i _ => left i) (fun i _ => right i)

theorem mem (d : Name A h k) (g : Name A h' k') :
    Parallel A (fun i => r (h i) (h' i)) (fun i => r (k i) (k' i)) where
  transfer := fun t => E.edge (d.linked t) (g.linked t)
  formula := by
    intro D inst f t
    obtain ⟨p,a,u⟩ := d.named t
    obtain ⟨q,b,v⟩ := g.named t
    simp only [u,v]
    exact TypedPure.mem (s := Inside r W) a b

theorem eq (d : Name A h k) (g : Name A h' k') :
    Parallel A (fun i => h i = h' i) (fun i => k i = k' i) where
  transfer := by
    intro a b t
    have m := d.linked t
    have n := g.linked t
    constructor
    · intro e
      rw [e] at m
      exact E.unique m n
    intro e
    rw [e] at m
    exact E.inj m n
  formula := by
    intro D inst f t
    obtain ⟨p,a,u⟩ := d.named t
    obtain ⟨q,b,v⟩ := g.named t
    have same : (fun j => k (f j) = k' (f j)) = (fun j => p j = q j) := by
      funext j
      rw [u,v]
      exact propext ⟨Subtype.ext,congrArg Subtype.val⟩
    rw [same]
    exact .eq a b

theorem neg (d : Parallel A P Q) :
    Parallel A (fun i => ¬ P i) (fun i => ¬ Q i) :=
  ⟨fun t => not_congr (d.transfer t),fun t => .neg (d.formula t)⟩

theorem both (d : Parallel A P Q) (g : Parallel A R S) :
    Parallel A (fun i => P i ∧ R i) (fun i => Q i ∧ S i) :=
  ⟨fun t => and_congr (d.transfer t) (g.transfer t),fun t => .both (d.formula t) (g.formula t)⟩

theorem either (d : Parallel A P Q) (g : Parallel A R S) :
    Parallel A (fun i => P i ∨ R i) (fun i => Q i ∨ S i) :=
  ⟨fun t => or_congr (d.transfer t) (g.transfer t),fun t => .either (d.formula t) (g.formula t)⟩

theorem imp (d : Parallel A P Q) (g : Parallel A R S) :
    Parallel A (fun i => P i → R i) (fun i => Q i → S i) :=
  ⟨fun t => imp_congr (d.transfer t) (g.transfer t),fun t => .imp (d.formula t) (g.formula t)⟩

theorem iff (d : Parallel A P Q) (g : Parallel A R S) :
    Parallel A (fun i => P i ↔ R i) (fun i => Q i ↔ S i) :=
  ⟨fun t => iff_congr (d.transfer t) (g.transfer t),fun t => .iff' (d.formula t) (g.formula t)⟩

#print axioms eq
end Parallel

end LTF.HUGE.Standard.Seed
