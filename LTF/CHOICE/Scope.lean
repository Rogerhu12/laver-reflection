import LTF.G.Predicates

/-! Scope carries the permitted projections of an environment. Extending
it on the left is a definitional operation, so inversion of a variable
does not use injectivity of type constructors on arbitrary types. -/
namespace LTF.CHOICE
open G

class Scope (β Γ : Type) where
  slot : (Γ → β) → Prop

variable {α β Γ : Type}

instance rootScope (β : Type) : Scope β β := ⟨fun f => f = id⟩

instance nextScope (β Γ : Type) [q : Scope β Γ] : Scope β (β × Γ) :=
  ⟨fun f => f = Prod.fst ∨ ∃ g, q.slot g ∧ f = fun z => g z.2⟩

def SlotVar (i : α → β) {Γ : Type} [q : Scope β Γ] (f : Γ → β) :=
  (∃ x, f = fun _ => i x) ∨ q.slot f

namespace SlotVar
variable {i : α → β}

theorem root : SlotVar i (fun z : β => z) := Or.inr rfl

theorem param [Scope β Γ] (x : α) : SlotVar i (fun _ : Γ => i x) := Or.inl ⟨x,rfl⟩

theorem top [Scope β Γ] : SlotVar i (fun z : β × Γ => z.1) := Or.inr (Or.inl rfl)

theorem wk [Scope β Γ] {f : Γ → β} (v : SlotVar i f) :
    SlotVar i (fun z : β × Γ => f z.2) := by
  rcases v with ⟨x,rfl⟩|v
  · exact param x
  exact Or.inr (Or.inr ⟨_,v,rfl⟩)

inductive Simple (i : α → β) : (β → β) → Prop
  | param (x : α) : Simple i (fun _ => i x)
  | root : Simple i (fun z => z)

theorem simple {f : β → β} (v : SlotVar i f) : Simple i f := by
  change (∃ x, f = fun _ => i x) ∨ f = id at v
  rcases v with ⟨x,rfl⟩|rfl
  · exact .param x
  exact .root

inductive Extended (i : α → β) {Γ : Type} [Scope β Γ] : (β × Γ → β) → Prop
  | param (x : α) : Extended i (fun _ => i x)
  | top : Extended i (fun z => z.1)
  | wk {f : Γ → β} : SlotVar i f → Extended i (fun z => f z.2)

theorem extended [q : Scope β Γ] {f : β × Γ → β} (v : SlotVar i f) : Extended i f := by
  change (∃ x, f = fun _ => i x) ∨ f = Prod.fst ∨ ∃ g, q.slot g ∧ f = fun z => g z.2 at v
  rcases v with ⟨x,rfl⟩|rfl|⟨g,h,rfl⟩
  · exact .param x
  · exact .top
  exact .wk (Or.inr h)
end SlotVar

inductive TypedPure (s : β → β → Prop) (i : α → β) : {Γ : Type} → [Scope β Γ] → (Γ → Prop) → Prop
  | eq {Γ : Type} [Scope β Γ] {f g : Γ → β} : SlotVar i f → SlotVar i g → TypedPure s i (fun z => f z = g z)
  | mem {Γ : Type} [Scope β Γ] {f g : Γ → β} : SlotVar i f → SlotVar i g → TypedPure s i (fun z => s (f z) (g z))
  | neg {Γ : Type} [Scope β Γ] {p : Γ → Prop} : TypedPure s i p → TypedPure s i (fun z => ¬ p z)
  | both {Γ : Type} [Scope β Γ] {p q : Γ → Prop} :
      TypedPure s i p → TypedPure s i q → TypedPure s i (fun z => p z ∧ q z)
  | either {Γ : Type} [Scope β Γ] {p q : Γ → Prop} :
      TypedPure s i p → TypedPure s i q → TypedPure s i (fun z => p z ∨ q z)
  | imp {Γ : Type} [Scope β Γ] {p q : Γ → Prop} :
      TypedPure s i p → TypedPure s i q → TypedPure s i (fun z => p z → q z)
  | iff' {Γ : Type} [Scope β Γ] {p q : Γ → Prop} :
      TypedPure s i p → TypedPure s i q → TypedPure s i (fun z => p z ↔ q z)
  | all {Γ : Type} [Scope β Γ] {p : Γ → β → Prop} :
      TypedPure s i (fun z : β × Γ => p z.2 z.1) → TypedPure s i (fun z => ∀ t, p z t)
  | ex {Γ : Type} [Scope β Γ] {p : Γ → β → Prop} :
      TypedPure s i (fun z : β × Γ => p z.2 z.1) → TypedPure s i (fun z => ∃ t, p z t)

def UseTV (s : β → β → Prop) (i : α → β) :=
  ∀ P : β → Prop, TypedPure s i P → (∃ y, P y) → ∃ x, P (i x)

def CutsFor (s : β → β → Prop) :=
  ∀ P : β → Prop, TypedPure s id P → Slice s P

macro "scope_pure" : tactic =>
  `(tactic| repeat' first
    | apply LTF.CHOICE.TypedPure.both
    | apply LTF.CHOICE.TypedPure.either
    | apply LTF.CHOICE.TypedPure.iff'
    | apply LTF.CHOICE.TypedPure.neg
    | apply LTF.CHOICE.TypedPure.imp
    | apply LTF.CHOICE.TypedPure.eq
    | apply LTF.CHOICE.TypedPure.mem
    | apply LTF.CHOICE.TypedPure.all
    | apply LTF.CHOICE.TypedPure.ex
    | exact LTF.CHOICE.SlotVar.root
    | exact LTF.CHOICE.SlotVar.top
    | exact LTF.CHOICE.SlotVar.param _
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.root)
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.top)
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.root))
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.top))
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.root)))
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.top)))
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.root))))
    | exact LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.wk (LTF.CHOICE.SlotVar.top)))))


variable [Scope β Γ] {s : β → β → Prop} {i : α → β}
namespace TypedPure
theorem double {x y p : Γ → β} (a : SlotVar i x) (b : SlotVar i y) (c : SlotVar i p) :
    TypedPure s i (fun z => Double s (x z) (y z) (p z)) := by
  unfold Double
  apply TypedPure.all
  exact .iff' (.mem .top (.wk c)) (.either (.eq .top (.wk a)) (.eq .top (.wk b)))

theorem op {x y p : Γ → β} (a : SlotVar i x) (b : SlotVar i y) (c : SlotVar i p) :
    TypedPure s i (fun z => OP s (x z) (y z) (p z)) := by
  unfold OP
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (double (.wk (.wk a)) (.wk (.wk a)) (.wk .top))
    (.both (double (.wk (.wk a)) (.wk (.wk b)) .top)
      (double (.wk .top) .top (.wk (.wk c))))

theorem reads {q x y : Γ → β} (a : SlotVar i q) (b : SlotVar i x) (c : SlotVar i y) :
    TypedPure s i (fun z => Reads s (q z) (x z) (y z)) := by
  unfold Reads
  apply TypedPure.ex
  exact .both (.mem .top (.wk a)) (op (.wk b) (.wk c) .top)


end TypedPure
#print axioms TypedPure.reads
end LTF.CHOICE
