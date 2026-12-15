import LTF.HUGE.Seed.Map

/-! Linked environments of bounded variables. The right-hand predicate may also be specialized with parameters from the image and additional free variables. This is the condition needed for Tarski–Vaught. -/
namespace LTF.HUGE.Standard.Seed
open G CHOICE TOP3.Separator
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {V W e : X}
variable {a b c d f g i j k l m n p q s t u v w x y z : X}
variable {E : Shift r V W e} {Γ Δ : Type}

structure Ctx (E : Shift r V W e) (Γ : Type) where
  left : Γ → Prop
  right : Γ → Prop
  link : Γ → Γ → Prop
  low : ∀ {a b}, link a b → left a
  high : ∀ {a b}, link a b → right b
  good : ∀ {D : Type} [Scope (Obj r W) D], (D → Γ) → Prop
  valid : ∀ {D : Type} [Scope (Obj r W) D] {f : D → Γ}, good f → ∀ d, right (f d)
  fixed : ∀ {a b}, link a b → ∀ {D : Type} [Scope (Obj r W) D], good (fun _ : D => b)
  lift : ∀ {D : Type} [Scope (Obj r W) D] {f : D → Γ}, good f →
    good (fun d : Obj r W × D => f d.2)

def Ctx.nil (E : Shift r V W e) : Ctx E Unit where
  left := fun _ => True
  right := fun _ => True
  link := fun _ _ => True
  low := fun _ => trivial
  high := fun _ => trivial
  good := fun _ => True
  valid := fun _ _ => trivial
  fixed := by intros; trivial
  lift := by intros; trivial

def Ctx.bind (A : Ctx E Γ) : Ctx E (X × Γ) where
  left := fun t => r t.1 V ∧ A.left t.2
  right := fun t => r t.1 W ∧ A.right t.2
  link := fun s t => Reads r e s.1 t.1 ∧ A.link s.2 t.2
  low := fun h => ⟨E.dom h.1,A.low h.2⟩
  high := fun h => ⟨E.ran h.1,A.high h.2⟩
  good := fun {D} _ f => (∃ p : D → Obj r W, SlotVar E.move p ∧ ∀ j, (f j).1 = (p j).val) ∧
    A.good (fun j => (f j).2)
  valid := by
    rintro D inst f ⟨⟨p,_,q⟩,g⟩ j
    exact ⟨(q j).symm ▸ (p j).property,A.valid g j⟩
  fixed := by
    rintro a b ⟨d,g⟩ D inst
    let t : Obj r V := ⟨a.1,E.dom d⟩
    exact ⟨⟨_,.param t,fun _ => ((E.read t).mp d).symm⟩,A.fixed g⟩
  lift := by
    rintro D inst f ⟨⟨p,u,q⟩,g⟩
    exact ⟨⟨_,.wk u,fun d => q d.2⟩,A.lift g⟩

structure Name (A : Ctx E Γ) (h k : Γ → X) : Prop where
  low : ∀ {a}, A.left a → r (h a) V
  high : ∀ {b}, A.right b → r (k b) W
  linked : ∀ {a b}, A.link a b → Reads r e (h a) (k b)
  named : ∀ {D : Type} [Scope (Obj r W) D] {f : D → Γ}, A.good f →
    ∃ p : D → Obj r W, SlotVar E.move p ∧ ∀ j, k (f j) = (p j).val

variable {A : Ctx E Γ} {h k h' k' : Γ → X}
variable {P Q R S : Γ → Prop}

theorem Name.param (d : Reads r e x y) :
    Name A (fun _ => x) (fun _ => y) where
  low := fun _ => E.dom d
  high := fun _ => E.ran d
  linked := fun _ => d
  named := by
    intro D inst f _
    let t : Obj r V := ⟨x,E.dom d⟩
    exact ⟨_,.param t,fun _ => ((E.read t).mp d).symm⟩

theorem Name.top : Name A.bind (fun t => t.1) (fun t => t.1) where
  low := fun h => h.1
  high := fun h => h.1
  linked := fun h => h.1
  named := fun h => h.1

theorem Name.wk (d : Name A h k) :
    Name A.bind (fun t => h t.2) (fun t => k t.2) where
  low := fun g => d.low g.2
  high := fun g => d.high g.2
  linked := fun g => d.linked g.2
  named := fun g => d.named g.2

structure Parallel (A : Ctx E Γ) (P Q : Γ → Prop) : Prop where
  transfer : ∀ {a b}, A.link a b → (P a ↔ Q b)
  formula : ∀ {D : Type} [Scope (Obj r W) D] {f : D → Γ}, A.good f →
    TypedPure (Inside r W) E.move (fun z => Q (f z))

theorem Parallel.closed {P Q : Prop}
    (h : Parallel (Ctx.nil E) (fun _ => P) (fun _ => Q)) : P ↔ Q :=
  h.transfer (a := ()) (b := ()) trivial

#print axioms Name.wk

end LTF.HUGE.Standard.Seed
