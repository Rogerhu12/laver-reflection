import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseStage

/-! Tarski--Vaught transfer for formulas over a pair of contexts.
Only the target predicate must be typed for the witness test. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ}

structure TVMap (r : X → X → Prop) (s : Y → Y → Prop) (i : X → Y) : Prop where
  inject : ∀ x y, i x = i y → x = y
  edge : ∀ x y, r x y ↔ s (i x) (i y)
  tv : UseTV s i

def more (i : X → Y) (m : Γ → Δ) (e : X × Γ) := (i e.1,m e.2)

structure Term (i : X → Y) (m : Γ → Δ) (x : Γ → X) (y : Δ → Y) : Prop where
  typed : SlotVar i y
  eqn : ∀ a, i (x a) = y (m a)

namespace Term
theorem param (x : X) : Term i m (fun _ => x) (fun _ => i x) := ⟨.param x,fun _ => rfl⟩
theorem top : Term i (more i m) Prod.fst Prod.fst := ⟨.top,fun _ => rfl⟩
theorem wk {x : Γ → X} {y : Δ → Y} (a : Term i m x y) :
    Term i (more i m) (fun e => x e.2) (fun e => y e.2) :=
  ⟨.wk a.typed,fun e => a.eqn e.2⟩
end Term

def Valid (i : X → Y) (z : Δ) := ∀ y, SlotVar i y → ∃ x, i x = y z

theorem Valid.more (i : X → Y) {z : Δ} (a : Valid i z) (x : X) : Valid i (i x,z) := by
  intro y v
  cases SlotVar.extended v with
  | param u => exact ⟨u,rfl⟩
  | top => exact ⟨x,rfl⟩
  | wk h => exact a _ h

theorem validImage (i : X → Y) (x : X) : Valid i (i x) := by
  intro y v
  cases SlotVar.simple v with
  | param u => exact ⟨u,rfl⟩
  | root => exact ⟨x,rfl⟩

structure Aligned (s : Y → Y → Prop) (i : X → Y) (m : Γ → Δ)
    (p : Γ → Prop) (q : Δ → Prop) : Prop where
  typed : TypedPure s i q
  agree : ∀ a, Valid i (m a) → (p a ↔ q (m a))

namespace Aligned
variable {p u : Γ → Prop} {q v : Δ → Prop}

theorem both (a : Aligned s i m p q) (b : Aligned s i m u v) :
    Aligned s i m (fun z => p z ∧ u z) (fun z => q z ∧ v z) :=
  ⟨.both a.typed b.typed,fun z h => and_congr (a.agree z h) (b.agree z h)⟩

theorem either (a : Aligned s i m p q) (b : Aligned s i m u v) :
    Aligned s i m (fun z => p z ∨ u z) (fun z => q z ∨ v z) :=
  ⟨.either a.typed b.typed,fun z h => or_congr (a.agree z h) (b.agree z h)⟩

theorem imp (a : Aligned s i m p q) (b : Aligned s i m u v) :
    Aligned s i m (fun z => p z → u z) (fun z => q z → v z) :=
  ⟨.imp a.typed b.typed,fun z h => by rw [a.agree z h,b.agree z h]⟩

theorem iff' (a : Aligned s i m p q) (b : Aligned s i m u v) :
    Aligned s i m (fun z => p z ↔ u z) (fun z => q z ↔ v z) :=
  ⟨.iff' a.typed b.typed,fun z h => by rw [a.agree z h,b.agree z h]⟩

end Aligned

end LTF.CHOICE.Collapse
