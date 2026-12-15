import LTF.CHOICE.CodeSets

namespace LTF.CHOICE.Syntax
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {f : X → Y}

theorem pushMap (f : X → Y) (a : Nat → X) (x : X) :
    (fun j => f (push a x j)) = push (fun j => f (a j)) (f x) := by
  funext j
  cases j <;> rfl

theorem satMove (E : Collapse.TVMap r s f) (p : Expr) (a : Nat → X) :
    sat r a p ↔ sat s (fun i => f (a i)) p := by
  induction p generalizing a with
  | eq i j => exact ⟨congrArg f,E.inject _ _⟩
  | mem i j => exact E.edge _ _
  | neg _ ih => exact not_congr (ih a)
  | both _ _ ih jh => exact and_congr (ih a) (jh a)
  | ex p ih =>
    let b := fun i => f (a i)
    have d := pureSat (r := s) (i := f) p (fun y => push b y) (by
      rintro (_|k)
      · exact .root
      exact .param (a k))
    refine Iff.trans ?_ (E.exAt d)
    apply exists_congr
    intro x
    have v := ih (push a x)
    rw [pushMap] at v
    exact v

theorem Coded.move {P : Predicate} (h : Coded P) (E : Collapse.TVMap r s f) (a : Nat → X) :
    P r a ↔ P s (fun i => f (a i)) := by
  obtain ⟨p,t⟩ := h
  exact (t _ _).trans ((satMove E p a).trans (t _ _).symm)

def triple (a : Nat → X) (b g p : X) := push (push (push a g) b) p

def avoid (P : Predicate) : Predicate := fun r a =>
  ∀ q, Lift.Raw.Below r (a 1) (a 2) q (a 0) → ¬ P r (push (tail a) q)

def addName (P : Predicate) : Predicate := fun r a =>
  ∃ x, P r (triple (push (tail (tail (tail a))) x) (a 1) (a 2) (a 0))

def skip : Nat → Nat
  | 0 => 0
  | n+1 => n+2

def insert : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | i+4 => i+4

theorem Coded.avoidCode {P : Predicate} (h : Coded P) : Coded (avoid P) := by
  unfold avoid
  apply Coded.all
  apply Coded.imp Coded.below
  apply Coded.neg
  apply (h.subst skip).congr
  intro X r a
  have e : (fun i => a (skip i)) = push (tail (tail a)) (a 0) := by
    funext i
    cases i <;> rfl
  rw [e]

theorem Coded.nameCode {P : Predicate} (h : Coded P) : Coded (addName P) := by
  unfold addName
  apply Coded.ex
  apply (h.subst insert).congr
  intro X r a
  have e : (fun i => a (insert i)) =
      triple (push (tail (tail (tail (tail a)))) (a 0)) (a 2) (a 3) (a 1) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  exact iff_of_eq (congrArg (P r) e)

#print axioms Coded.move
end LTF.CHOICE.Syntax
