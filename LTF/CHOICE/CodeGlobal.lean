import LTF.CHOICE.CodeForce

/-! Testing universal forcing by a dense family of generics. This
direction permits choosing a definable filter through each condition. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F Q : Predicate}

theorem compile (p : Expr) : ∃ Q : Predicate, Interprets (fun r a => sat r a p) Q := by
  induction p with
  | eq i j => exact ⟨_,Interprets.eq i j⟩
  | mem i j => exact ⟨_,Interprets.mem i j⟩
  | neg p ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,h.neg⟩
  | both p q ih jh =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,t⟩ := jh
    exact ⟨_,h.both t⟩
  | ex p ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨_,h.ex⟩

theorem Coded.compile (h : Coded F) : ∃ Q : Predicate, Interprets F Q := by
  obtain ⟨p,t⟩ := h
  obtain ⟨Q,u⟩ := Syntax.compile p
  exact ⟨Q,u.code,u.mono,fun C a => (t _ _).trans (u.truth C a)⟩

def universal (Q : Predicate) : Predicate := fun r a =>
  ∀ p, r p (a 0) → ¬ avoid Q r (push a p)

theorem Coded.universalCode (h : Coded Q) : Coded (universal Q) := by
  unfold universal
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.neg
  apply h.avoidCode.congr
  intro X r a
  have k : push (tail a) (a 0) = a := by
    funext n
    cases n <;> rfl
  rw [k]

def globalAt (Q : Predicate) (P : Poset r) (a : Nat → X) :=
  Q r (push (push a P.graph) P.base)

theorem Interprets.sound (u : Interprets F Q) (P : Poset r) (a : Nat → X)
    (h : globalAt (universal Q) P a) {H : P.Cond → Prop} (C : P.Context H) :
    F C.mem (fun j => C.eval (a j)) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨p,m,k⟩ := (u.neg.truth C a).mp n
  exact h p.val p.property k

theorem Interprets.dense (u : Interprets F Q) (P : Poset r) (a : Nat → X)
    (all : ∀ p : P.Cond, ∃ (H : P.Cond → Prop) (C : P.Context H),
      H p ∧ F C.mem (fun j => C.eval (a j))) : globalAt (universal Q) P a := by
  intro p m n
  obtain ⟨H,C,g,k⟩ := all ⟨p,m⟩
  exact (u.neg.truth C a).mpr ⟨⟨p,m⟩,g,n⟩ k

structure Universal (F R : Predicate) : Prop where
  code : Coded R
  sound : ∀ {X : Type} {r : X → X → Prop} {P : Poset r} {a : Nat → X},
    globalAt R P a → ∀ {H : P.Cond → Prop} (C : P.Context H),
      F C.mem (fun j => C.eval (a j))
  dense : ∀ {X : Type} {r : X → X → Prop} {P : Poset r} {a : Nat → X},
    (∀ p : P.Cond, ∃ (H : P.Cond → Prop) (C : P.Context H),
      H p ∧ F C.mem (fun j => C.eval (a j))) → globalAt R P a

theorem Coded.universal (h : Coded F) : ∃ R : Predicate, Universal F R := by
  obtain ⟨Q,u⟩ := h.compile
  refine ⟨Syntax.universal Q,u.code.universalCode,?_,?_⟩
  · intro X r P a v H C
    exact u.sound P a v C
  intro X r P a v
  exact u.dense P a v

#print axioms Coded.universal
end LTF.CHOICE.Syntax
