import LTF.CHOICE.Scope
import LTF.CHOICE.Extension

/-! A panel describes the changes of ground coordinates under which
a predicate must still be a pure formula. Binding one set variable
adds one name to the panel. -/
namespace LTF.CHOICE
open G
variable {X Γ Δ Θ : Type}

structure Panel (X Γ : Type) where
  allows : ∀ {Δ : Type} [Scope X Δ], (Δ → Γ) → Prop
  const : ∀ {Δ : Type} [Scope X Δ] (x : Γ), allows (fun _ : Δ => x)
  weaken : ∀ {Δ : Type} [Scope X Δ] {f : Δ → Γ}, allows f → allows (fun e : X × Δ => f e.2)

namespace Panel
variable (S : Panel X Γ)

def Coord (x : Γ → X) :=
  ∀ {Δ : Type} [Scope X Δ] {f : Δ → Γ}, S.allows f → SlotVar id (fun e => x (f e))

def Present (r : X → X → Prop) (R : Γ → X → Prop) :=
  ∀ {Δ : Type} [Scope X Δ] {f : Δ → Γ} {p : Δ → X}, S.allows f → SlotVar id p →
    TypedPure r id (fun e => R (f e) (p e))

def add : Panel X (X × Γ) where
  allows := fun f => SlotVar id (fun e => (f e).1) ∧ S.allows (fun e => (f e).2)
  const x := ⟨.param x.1,S.const x.2⟩
  weaken h := ⟨.wk h.1,S.weaken h.2⟩

theorem first : S.add.Coord Prod.fst := by
  intro Δ instScope f h
  exact h.1

theorem old {x : Γ → X} (d : S.Coord x) :
    S.add.Coord (fun e => x e.2) := by
  intro Δ instScope f h
  exact d h.2

theorem param (x : X) : S.Coord (fun _ => x) := by
  intro Δ instScope f _
  exact .param x

def single (X : Type) : Panel X X where
  allows := fun f => SlotVar id f
  const x := .param x
  weaken h := .wk h

theorem root : (single X).Coord id := by
  intro Δ instScope f h
  exact h

end Panel

namespace Poset.Context
variable {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (S : Panel X Γ) (η : Γ → Θ)

def Names [Scope C.Universe Θ] :=
  ∀ v : Θ → C.Universe, SlotVar id v → ∃ x, S.Coord x ∧ ∀ e, C.eval (x e) = v (η e)

theorem more [Scope C.Universe Θ] (h : C.Names S η) :
    C.Names S.add (fun e => (C.eval e.1,η e.2)) := by
  intro v a
  cases SlotVar.extended a with
  | param y =>
    obtain ⟨x,m⟩ := C.rep y
    exact ⟨_,S.add.param x,fun _ => m⟩
  | top => exact ⟨_,S.first,fun _ => rfl⟩
  | wk d =>
    obtain ⟨x,k,t⟩ := h _ d
    exact ⟨_,S.old k,fun e => t e.2⟩

theorem one : C.Names (Panel.single X) C.eval := by
  intro v a
  cases SlotVar.simple a with
  | param y =>
    obtain ⟨x,m⟩ := C.rep y
    exact ⟨_,(Panel.single X).param x,fun _ => m⟩
  | root => exact ⟨_,Panel.root,fun _ => rfl⟩

end Poset.Context
end LTF.CHOICE
