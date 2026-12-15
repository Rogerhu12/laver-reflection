import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseLogic

/-! Specializing the old parameters of a quantifier. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y Γ Δ : Type} [Scope Y Δ] [Scope Y Γ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ}

section
def Subst (i : X → Y) (v : Γ → Δ) :=
  ∀ x, SlotVar i x → SlotVar i (fun a => x (v a))

theorem Subst.lift {v : Γ → Δ} (h : Subst i v) : Subst i (more id v : Y × Γ → Y × Δ) := by
  intro y a
  cases SlotVar.extended a with
  | param x => exact .param x
  | top => exact .top
  | wk b => exact .wk (h _ b)

theorem pureSubst {P : Δ → Prop} (a : TypedPure s i P) {v : Γ → Δ} (h : Subst i v) :
    TypedPure s i (fun e => P (v e)) := by
  induction a generalizing Γ with
  | eq b c => exact .eq (h _ b) (h _ c)
  | mem b c => exact .mem (h _ b) (h _ c)
  | neg _ ih => exact .neg (ih h)
  | both _ _ ih jh => exact .both (ih h) (jh h)
  | either _ _ ih jh => exact .either (ih h) (jh h)
  | imp _ _ ih jh => exact .imp (ih h) (jh h)
  | iff' _ _ ih jh => exact .iff' (ih h) (jh h)
  | all _ ih => exact .all (ih h.lift)
  | ex _ ih => exact .ex (ih h.lift)

theorem atOld {P : Y × Δ → Prop} (a : TypedPure s i P) {z : Δ} (h : Valid i z) :
    TypedPure s i (fun y => P (y,z)) := by
  refine pureSubst a (v := fun y => (y,z)) ?_
  intro v u
  cases SlotVar.extended u with
  | param x => exact .param x
  | top => exact .root
  | wk b =>
    obtain ⟨x,e⟩ := h _ b
    have q : SlotVar i (fun _ : Y => i x) := .param x
    rw [e] at q
    exact q

end
omit [Scope Y Γ]
namespace TVMap
variable (E : TVMap r s i) {p : Γ → X → Prop} {q : Δ → Y → Prop}
  {a b : Γ → X} {u v : Δ → Y}
include E

theorem eq (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun z => a z = b z) (fun z => u z = v z) := by
  refine ⟨.eq x.typed y.typed,?_⟩
  intro z _
  rw [← x.eqn,← y.eqn]
  exact ⟨congrArg i,E.inject _ _⟩

theorem mem (x : Term i m a u) (y : Term i m b v) :
    Aligned s i m (fun z => r (a z) (b z)) (fun z => s (u z) (v z)) := by
  refine ⟨.mem x.typed y.typed,?_⟩
  intro z _
  rw [← x.eqn,← y.eqn]
  exact E.edge _ _

theorem ex (h : Aligned s i (more i m) (fun e => p e.2 e.1) (fun e => q e.2 e.1)) :
    Aligned s i m (fun z => ∃ x, p z x) (fun z => ∃ y, q z y) := by
  refine ⟨.ex h.typed,?_⟩
  intro z v
  constructor
  · rintro ⟨x,k⟩
    exact ⟨i x,(h.agree (x,z) (Valid.more i v x)).mp k⟩
  intro k
  obtain ⟨x,hx⟩ := E.tv _ (atOld h.typed v) k
  exact ⟨x,(h.agree (x,z) (Valid.more i v x)).mpr hx⟩

theorem all (h : Aligned s i (more i m) (fun e => p e.2 e.1) (fun e => q e.2 e.1)) :
    Aligned s i m (fun z => ∀ x, p z x) (fun z => ∀ y, q z y) := by
  refine ⟨.all h.typed,?_⟩
  intro z v
  constructor
  · intro k y
    apply Classical.byContradiction
    intro no
    obtain ⟨x,hx⟩ := E.tv _ (.neg (atOld h.typed v)) ⟨y,no⟩
    exact hx ((h.agree (x,z) (Valid.more i v x)).mp (k x))
  exact fun k x => (h.agree (x,z) (Valid.more i v x)).mpr (k _)

end TVMap
#print axioms TVMap.all
end LTF.CHOICE.Collapse
