import LTF.CHOICE.Scope
import LTF.CHOICE.Forcing

/-! The truth lemma for every pure formula, with parameters and
quantifiers interpreted in the quotient. -/
namespace LTF.CHOICE.Poset
open G
variable {X Γ Θ : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {S : Panel X Γ} (C : P.Context H) {η : Γ → Θ} [Scope C.Universe Θ]

theorem representEq {a b : Θ → C.Universe} (v : C.Names S η)
    (ha : SlotVar id a) (hb : SlotVar id b) :
    Represents C S (fun e => a (η e) = b (η e)) := by
  obtain ⟨x,i,u⟩ := v _ ha
  obtain ⟨y,j,w⟩ := v _ hb
  refine ⟨fun e p => P.Equates p (x e) (y e),?_,?_,?_⟩
  · intro Δ instScope f p h k
    exact P.pureEquates k (i h) (j h)
  · intro e p q l t
    exact t.weaken C.rows C.sep p.property (belowOfLe l)
  intro e
  change (a (η e) = b (η e)) ↔ _
  rw [← u,← w,C.eq_eval]
  exact Iff.rfl

theorem representMem {a b : Θ → C.Universe} (v : C.Names S η)
    (ha : SlotVar id a) (hb : SlotVar id b) :
    Represents C S (fun e => C.mem (a (η e)) (b (η e))) := by
  obtain ⟨x,i,u⟩ := v _ ha
  obtain ⟨y,j,w⟩ := v _ hb
  refine ⟨fun e p => ∃ a, P.Active (y e) p a ∧ P.Equates p (x e) a,?_,?_,?_⟩
  · intro Δ instScope f p h k
    apply TypedPure.ex
    exact .both (P.pureActive (.wk (j h)) (.wk k) .top)
      (P.pureEquates (.wk k) (.wk (i h)) .top)
  · rintro e p q l ⟨a,t,g⟩
    exact ⟨a,t.mono p.property (belowOfLe l),g.weaken C.rows C.sep p.property (belowOfLe l)⟩
  intro e
  change C.mem (a (η e)) (b (η e)) ↔ _
  rw [← u,← w]
  exact C.activeAt _ _

theorem truth {A : Θ → Prop} (d : TypedPure C.mem id A) (v : C.Names S η) :
    Represents C S (fun e => A (η e)) := by
  induction d generalizing Γ with
  | eq a b => exact representEq C v a b
  | mem a b => exact representMem C v a b
  | neg _ ih => exact (ih v).neg
  | both _ _ ih jh => exact (ih v).both (jh v)
  | either _ _ ih jh => exact (ih v).either (jh v)
  | imp _ _ ih jh => exact (ih v).imp (jh v)
  | iff' _ _ ih jh => exact (ih v).iff' (jh v)
  | ex _ ih =>
    apply (ih (C.more S η v)).ex.congr
    intro e
    constructor
    · exact fun ⟨x,h⟩ => ⟨C.eval x,h⟩
    rintro ⟨a,h⟩
    obtain ⟨x,rfl⟩ := C.rep a
    exact ⟨x,h⟩
  | all _ ih =>
    apply (ih (C.more S η v)).neg.ex.neg.congr
    intro e
    constructor
    · intro h a
      obtain ⟨x,rfl⟩ := C.rep a
      exact Classical.byContradiction fun k => h ⟨x,k⟩
    exact fun h k => (Classical.choose_spec k) (h _)

theorem unary {Q : C.Universe → Prop} (d : TypedPure C.mem id Q) :
    ∃ R : X → X → Prop, (∀ {Δ : Type} [Scope X Δ] {i p : Δ → X}, SlotVar id i → SlotVar id p →
      TypedPure r id (fun e => R (i e) (p e))) ∧
      (∀ a, P.order.Open (fun p => R a p.val)) ∧
      ∀ a, Q (C.eval a) ↔ ∃ p : P.Cond, H p ∧ R a p.val :=
  truth C d C.one

#print axioms unary
end LTF.CHOICE.Poset
