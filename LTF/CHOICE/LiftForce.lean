import LTF.CHOICE.Scope
import LTF.CHOICE.LiftCritical

/-! Uniform forcing below a condition, and uniformly at the top.
Testing all generics is justified by the existence of a ground
generic through each single condition. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

def Rich (r : X → X → Prop) :=
  ∀ Q : Poset r, ∀ p : Q.Cond, ∃ H, Q.Ground H ∧ H p

theorem rich {M : Type} [LTF.A.Model.Ops M] [LTF.A.Model.IsPA M]
    (w : LTF.DESCENT.World M X) : Rich w.mem := by
  intro Q p
  obtain ⟨H,g,h,_⟩ := GroundCode.through w Q p
  exact ⟨H,g,h⟩

variable {U : Panel X Γ} {T : Assertion r Γ}

/-- A fixed pure relation with four variable blocks: carrier, order
graph, parameters and a condition. -/
def Relative (r : X → X → Prop) (U : Panel X Γ) (T : Assertion r Γ) :=
  ∃ R : X → X → Γ → X → Prop,
    (∀ {Δ : Type} [Scope X Δ] {d g p : Δ → X} {f : Δ → Γ},
      SlotVar id d → SlotVar id g → U.allows f → SlotVar id p →
      TypedPure r id (fun e => R (d e) (g e) (f e) (p e))) ∧
    ∀ (Q : Poset r) (f : Γ) (p : Q.Cond), R Q.base Q.graph f p.val ↔
      ∀ {H : Q.Cond → Prop} (C : Q.Context H), H p → T C f

theorem Uniform.relative (u : Uniform r U T) (S : Sets r) (w : Rich r) :
    Relative r U T := by
  obtain ⟨R,d,o,t⟩ := u.neg
  refine ⟨fun b g f p => ∀ q, Raw.Below r b g q p → ¬ R b g f q,?_,?_⟩
  · intro Δ instScope b g p f hb hg hf hp
    apply TypedPure.all
    exact .imp (Raw.below (.wk hb) (.wk hg) .top (.wk hp))
      (.neg (d (.wk hb) (.wk hg) (U.weaken hf) .top))
  intro Q f p
  constructor
  · intro h H C m
    apply Classical.byContradiction
    intro no
    obtain ⟨q,k,b⟩ := (t C f).mp no
    obtain ⟨z,_,l,v⟩ := C.gen.meet m k
    exact h z.val ⟨z.property,l⟩ (o Q S.rows S.sep f v b)
  intro h z l b
  let q : Q.Cond := ⟨z,l.1⟩
  obtain ⟨H,g,m⟩ := w Q q
  let C : Q.Context H := ⟨S.rows,S.sep,g⟩
  exact ((t C f).mpr ⟨q,m,b⟩) (h C (g.up (p := q) (q := p) l.2 m))

def Global (r : X → X → Prop) (U : Panel X Γ) (T : Assertion r Γ) :=
  ∃ R : X → X → Γ → Prop,
    (∀ {Δ : Type} [Scope X Δ] {d g : Δ → X} {f : Δ → Γ}, SlotVar id d → SlotVar id g → U.allows f →
      TypedPure r id (fun e => R (d e) (g e) (f e))) ∧
    ∀ (Q : Poset r) (f : Γ), R Q.base Q.graph f ↔
      ∀ {H : Q.Cond → Prop} (C : Q.Context H), T C f

theorem Uniform.atTop (u : Uniform r U T) (S : Sets r) (w : Rich r) :
    Global r U T := by
  obtain ⟨R,d,g⟩ := u.relative S w
  refine ⟨fun b k f => ∀ p, r p b → R b k f p,?_,?_⟩
  · intro Δ instScope b k f hb hk hf
    apply TypedPure.all
    exact .imp (.mem .top (.wk hb)) (d (.wk hb) (.wk hk) (U.weaken hf) .top)
  intro Q f
  constructor
  · intro h H C
    obtain ⟨p,m⟩ := C.gen.inhabited
    exact (g Q f p).mp (h _ p.property) C m
  intro h p m
  exact (g Q f ⟨p,m⟩).mpr (fun C _ => h C)

#print axioms Uniform.relative
#print axioms Uniform.atTop
end LTF.CHOICE.Lift
