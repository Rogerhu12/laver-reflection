import LTF.UG3.ToRelative

/-! Check a concrete parameter substitution without renaming any of
    the bound names of the set-theoretic test. An accidental capture
    on either side is rejected at the corresponding variable occurrence. -/
namespace LTF.UG3.Arity
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (maps)
open EntryCanon (query)
open Three (off tag fresh alpha)
set_option maxRecDepth 8192

open Coordinates (replace)
open Relativize (rel)

def point (vals : Nat → Nat) (l : List Nat) (i j : Nat) :=
  if l.contains i then i == j else !(l.contains j) && vals i == j

def aligned (v : Nat) (vals : Nat → Nat) : Formula → Formula → List Nat → Bool
  | eq i j, eq a b, l | mem i j, mem a b, l =>
      point vals l i a && point vals l j b
  | neg p, neg q, l => aligned v vals p q l
  | imp p q, imp a b, l => aligned v vals p a l && aligned v vals q b l
  | all i p, all j q, l => i == j && i != v && aligned v vals p q (i::l)
  | _, _, _ => false

variable {v z i j k : Nat} {vals left right : Nat → Nat}
    {l : List Nat} {p q : Formula}

private theorem atBinder (d : ∀ x y, point vals l x y = true → left x = right y)
    (a : point vals (k::l) i j = true) :
    replace left k z i = replace right k z j := by
  by_cases e : k = i
  · subst k
    have u : i = j := by simpa [point] using a
    subst j
    simp [replace]
  · by_cases f : k = j
    · subst k
      by_cases h : i ∈ l <;> simp [point,h,Ne.symm e] at a
    · have m : point vals l i j = true := by
        by_cases h : i ∈ l <;> simpa [point,h,Ne.symm e,Ne.symm f] using a
      simp [replace,e,f,d i j m]

private theorem sound (a : aligned v vals p q l = true) (z : Nat)
    (d : ∀ x y, point vals l x y = true → left x = right y) :
    realize v z left p = realize v z right q ∧ unbound v q := by
  induction p generalizing q l z left right with
  | eq i j =>
    cases q <;> simp [aligned] at a
    exact ⟨by simp [realize,d _ _ a.1,d _ _ a.2],trivial⟩
  | mem i j =>
    cases q <;> simp [aligned] at a
    exact ⟨by simp [realize,d _ _ a.1,d _ _ a.2],trivial⟩
  | neg p hp =>
    cases q <;> simp [aligned] at a
    have u := hp a z d
    exact ⟨by simp [realize,u.1],u.2⟩
  | imp p r hp hr =>
    cases q <;> simp [aligned] at a
    have u := hp a.1 z d
    have w := hr a.2 z d
    exact ⟨by simp [realize,u.1,w.1],u.2,w.2⟩
  | all i p hp =>
    cases q <;> simp only [aligned,Bool.and_eq_true,beq_iff_eq] at a <;> try contradiction
    case all j q =>
      obtain ⟨⟨e,n⟩,a⟩ := a
      subst j
      have m : i ≠ v := by simpa using n
      have u := hp (l := i::l) (q := q) (left := replace left i z) (right := replace right i z)
        a (z+1) (fun _ _ h => atBinder d h)
      exact ⟨by simp [realize,u.1],m,u.2⟩

structure Aligned (v : Nat) (vals : Nat → Nat) (p q : Formula) : Prop where
  check : aligned v vals p q [] = true
  scope : q.bound ≤ 1024

def align (hv : v < 1024) (h : Aligned v vals p q) :
    Seq [] (iff (realize v 1024 vals p) (rel v q)) := by
  have d := sound (left := vals) (right := id) h.check 1024 (by
    intro x y a
    simpa [point] using a)
  rw [d.1]
  exact restore q h.scope hv d.2

end LTF.UG3.Arity
