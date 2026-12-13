import LTF.G.Rows

/-! Semantic typing rules for open pure formulas. Only parameters in the image
and projections may occur as terms. Extra binders extend a context on the left. -/
namespace LTF.G

variable {α β : Type}

inductive Var (i : α → β) : {Γ : Type} → (Γ → β) → Prop
  | root : Var i (fun z : β => z)
  | param {Γ : Type} (x : α) : Var i (fun _ : Γ => i x)
  | top {Γ : Type} : Var i (fun z : β × Γ => z.1)
  | wk {Γ : Type} {f : Γ → β} : Var i f → Var i (fun z : β × Γ => f z.2)

inductive Pure (s : β → β → Prop) (i : α → β) : {Γ : Type} → (Γ → Prop) → Prop
  | eq {Γ : Type} {f g : Γ → β} : Var i f → Var i g → Pure s i (fun z => f z = g z)
  | mem {Γ : Type} {f g : Γ → β} : Var i f → Var i g → Pure s i (fun z => s (f z) (g z))
  | neg {Γ : Type} {p : Γ → Prop} : Pure s i p → Pure s i (fun z => ¬ p z)
  | both {Γ : Type} {p q : Γ → Prop} :
      Pure s i p → Pure s i q → Pure s i (fun z => p z ∧ q z)
  | either {Γ : Type} {p q : Γ → Prop} :
      Pure s i p → Pure s i q → Pure s i (fun z => p z ∨ q z)
  | imp {Γ : Type} {p q : Γ → Prop} :
      Pure s i p → Pure s i q → Pure s i (fun z => p z → q z)
  | iff' {Γ : Type} {p q : Γ → Prop} :
      Pure s i p → Pure s i q → Pure s i (fun z => p z ↔ q z)
  | all {Γ : Type} {p : Γ → β → Prop} :
      Pure s i (fun z : β × Γ => p z.2 z.1) → Pure s i (fun z => ∀ t, p z t)
  | ex {Γ : Type} {p : Γ → β → Prop} :
      Pure s i (fun z : β × Γ => p z.2 z.1) → Pure s i (fun z => ∃ t, p z t)

def TV (s : β → β → Prop) (i : α → β) :=
  ∀ P : β → Prop, Pure s i P → (∃ y, P y) → ∃ x, P (i x)

def Comprehension (s : β → β → Prop) :=
  ∀ P : β → Prop, Pure s id P → Slice s P

macro "g_pure" : tactic =>
  `(tactic| repeat' first
    | apply LTF.G.Pure.both
    | apply LTF.G.Pure.either
    | apply LTF.G.Pure.iff'
    | apply LTF.G.Pure.neg
    | apply LTF.G.Pure.imp
    | apply LTF.G.Pure.eq
    | apply LTF.G.Pure.mem
    | apply LTF.G.Pure.all
    | apply LTF.G.Pure.ex
    | exact LTF.G.Var.root
    | exact LTF.G.Var.top
    | exact LTF.G.Var.param _
    | exact LTF.G.Var.wk (LTF.G.Var.root)
    | exact LTF.G.Var.wk (LTF.G.Var.top)
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.root))
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.top))
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.root)))
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.top)))
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.root))))
    | exact LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.wk (LTF.G.Var.top)))))

end LTF.G
