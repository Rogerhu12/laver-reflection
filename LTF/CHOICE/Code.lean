import LTF.CHOICE.Scope
import LTF.CHOICE.Vaught

/-! Formulas with a stack of variables. A single code describes a
predicate in all the ground structures and all the quotients. This
allows another forcing translation to be applied to the first one. -/
namespace LTF.CHOICE.Syntax
open G

inductive Expr
  | eq (i j : Nat)
  | mem (i j : Nat)
  | neg (p : Expr)
  | both (p q : Expr)
  | ex (p : Expr)

abbrev Predicate := ∀ {X : Type}, (X → X → Prop) → (Nat → X) → Prop
variable {X Y Γ : Type} [Scope X Γ] {r : X → X → Prop} {s : Y → Y → Prop}

def push (a : Nat → X) (x : X) : Nat → X
  | 0 => x
  | k+1 => a k

def tail (a : Nat → X) (i : Nat) := a (i+1)

def sat (r : X → X → Prop) (a : Nat → X) : Expr → Prop
  | .eq i j => a i = a j
  | .mem i j => r (a i) (a j)
  | .neg p => ¬ sat r a p
  | .both p q => sat r a p ∧ sat r a q
  | .ex p => ∃ x, sat r (push a x) p

def Coded (P : Predicate) : Prop :=
  ∃ p : Expr, ∀ {X : Type} (r : X → X → Prop) (a : Nat → X), P r a ↔ sat r a p

theorem pureSat (p : Expr) {i : Y → X} (a : Γ → Nat → X)
    (d : ∀ n, SlotVar i (fun z => a z n)) : TypedPure r i (fun z => sat r (a z) p) := by
  induction p generalizing Γ with
  | eq u v => exact .eq (d u) (d v)
  | mem u v => exact .mem (d u) (d v)
  | neg p ih => exact .neg (ih _ d)
  | both p q ih jh => exact .both (ih _ d) (jh _ d)
  | ex p ih =>
    rw [show (fun z => sat r (a z) p.ex) = (fun z => ∃ x, sat r (push (a z) x) p) from rfl]
    apply TypedPure.ex
    apply ih (fun z : X × Γ => push (a z.2) z.1)
    rintro (_|k)
    · exact .top
    exact .wk (d k)

def raised (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

def rename (f : Nat → Nat) : Expr → Expr
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .neg p => .neg (rename f p)
  | .both p q => .both (rename f p) (rename f q)
  | .ex p => .ex (rename (raised f) p)

theorem satRename (a : Nat → X) (p : Expr) (f : Nat → Nat) :
    sat r a (rename f p) ↔ sat r (fun j => a (f j)) p := by
  induction p generalizing a f with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | neg _ ih => exact not_congr (ih a f)
  | both _ _ ih jh => exact and_congr (ih a f) (jh a f)
  | ex p ih =>
    rw [rename,sat,sat]
    apply exists_congr
    intro x
    have e : (fun j => push a x (raised f j)) = push (fun j => a (f j)) x := by
      funext j
      cases j <;> rfl
    rw [ih,e]

namespace Coded
variable {P Q : Predicate}

theorem pure (p : Coded P) {i : Y → X} (a : Γ → Nat → X)
    (d : ∀ n, SlotVar i (fun z => a z n)) : TypedPure r i (fun z => P r (a z)) := by
  obtain ⟨v,h⟩ := p
  simp only [h]
  exact pureSat v a d

theorem subst (p : Coded P) (f : Nat → Nat) :
    Coded (fun r a => P r (fun j => a (f j))) := by
  obtain ⟨v,h⟩ := p
  exact ⟨rename f v,fun r a => (h r _).trans (satRename a v f).symm⟩

theorem congr (p : Coded P) (h : ∀ {X : Type} (r : X → X → Prop) a, P r a ↔ Q r a) :
    Coded Q := by
  obtain ⟨v,t⟩ := p
  exact ⟨v,fun r a => (h r a).symm.trans (t r a)⟩

theorem eq {i j : Nat} : Coded (fun _ a => a i = a j) :=
  ⟨.eq i j,fun _ _ => Iff.rfl⟩

theorem mem {i j : Nat} : Coded (fun r a => r (a i) (a j)) :=
  ⟨.mem i j,fun _ _ => Iff.rfl⟩

theorem neg (p : Coded P) : Coded (fun r a => ¬ P r a) := by
  obtain ⟨v,h⟩ := p
  exact ⟨.neg v,fun r a => not_congr (h r a)⟩

theorem both (p : Coded P) (q : Coded Q) : Coded (fun r a => P r a ∧ Q r a) := by
  obtain ⟨v,h⟩ := p
  obtain ⟨u,k⟩ := q
  exact ⟨.both v u,fun r a => and_congr (h r a) (k r a)⟩

theorem imp (p : Coded P) (q : Coded Q) : Coded (fun r a => P r a → Q r a) := by
  apply (p.both q.neg).neg.congr
  exact fun _ _ => ⟨fun h a => Classical.byContradiction (fun n => h ⟨a,n⟩),
    fun h t => t.2 (h t.1)⟩

theorem iff' (p : Coded P) (q : Coded Q) : Coded (fun r a => P r a ↔ Q r a) := by
  apply ((p.imp q).both (q.imp p)).congr
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem either (p : Coded P) (q : Coded Q) : Coded (fun r a => P r a ∨ Q r a) := by
  apply (p.neg.imp q).congr
  exact fun _ _ => ⟨fun h => (Classical.em _).imp id h,fun h n => h.resolve_left n⟩

variable {A : ∀ {X : Type}, (X → X → Prop) → (Nat → X) → X → Prop}

theorem ex (p : Coded (fun r a => A r (tail a) (a 0))) :
    Coded (fun r a => ∃ x, A r a x) := by
  obtain ⟨v,h⟩ := p
  exact ⟨.ex v,fun r a => exists_congr fun x => h r (push a x)⟩

theorem all (p : Coded (fun r a => A r (tail a) (a 0))) :
    Coded (fun r a => ∀ x, A r a x) := by
  apply (ex (A := fun r a x => ¬ A r a x) p.neg).neg.congr
  exact fun _ _ => ⟨fun h x => Classical.byContradiction (fun n => h ⟨x,n⟩),
    fun h ⟨x,g⟩ => g (h x)⟩

end Coded
#print axioms Coded.pure
end LTF.CHOICE.Syntax
