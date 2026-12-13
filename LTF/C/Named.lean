import LTF.C.Hilbert
import LTF.C.Satisfaction

/-! Convert finite-slot membership formulas to named Hilbert syntax.
The first unused name is increased at each binder. -/
namespace LTF.C
namespace Hilbert.Formula

variable {U : Type}

def set (ρ : Nat → U) (i : Nat) (x : U) (j : Nat) := if j = i then x else ρ j

def holds (r : U → U → Prop) (ρ : Nat → U) : Formula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => r (ρ i) (ρ j)
  | .neg p => ¬ holds r ρ p
  | .imp p q => holds r ρ p → holds r ρ q
  | .all i p => ∀ x, holds r (set ρ i x) p

theorem holds_ex (r : U → U → Prop) (ρ : Nat → U) (i : Nat) (p : Formula) :
    holds r ρ (ex i p) ↔ ∃ x, holds r (set ρ i x) p := by
  simp [ex,holds]

theorem holds_conj (r : U → U → Prop) (ρ : Nat → U) (p q : Formula) :
    holds r ρ (conj p q) ↔ holds r ρ p ∧ holds r ρ q := by
  simp [conj,holds]

def cons (a b : Nat) := 2^a * (2*b + 1)

/-- Tags in order are equality, membership, negation, implication, universal
quantification. A node is a pair of its tag and a list of child codes. -/
def number : Formula → Nat
  | .eq i j => cons 0 (cons i (cons j 0))
  | .mem i j => cons 1 (cons i (cons j 0))
  | .neg p => cons 2 (cons p.number 0)
  | .imp p q => cons 3 (cons p.number (cons q.number 0))
  | .all i p => cons 4 (cons i (cons p.number 0))

end Hilbert.Formula

namespace Sat
open Hilbert Hilbert.Formula
variable {n : Nat} {U : Type}

def name : {n : Nat} → Form n → (Fin n → Nat) → Nat → Formula
  | _, .eq i j, v, _ => .eq (v i) (v j)
  | _, .mem i j, v, _ => .mem (v i) (v j)
  | _, .neg p, v, d => .neg (name p v d)
  | _, .and p q, v, d => .conj (name p v d) (name q v d)
  | _, .ex p, v, d => .ex d (name p (push d v) (d+1))

theorem name_eval (r : U → U → Prop) (p : Form n) (v : Fin n → Nat)
    (d : Nat) (h : ∀ j, v j < d) (ρ : Nat → U) :
    holds r ρ (name p v d) ↔ eval r (fun _ => True) p (ρ ∘ v) := by
  induction p generalizing d ρ with
  | eq | mem => rfl
  | neg _ ih => exact not_congr (ih v d h ρ)
  | and _ _ ih jh => rw [name,holds_conj]; exact and_congr (ih v d h ρ) (jh v d h ρ)
  | ex p ih =>
    rw [name,holds_ex,eval]
    refine exists_congr fun x => ?_
    have le : ∀ j, push d v j < d+1 :=
      push_range (D := fun a => a < d+1) (Nat.lt_succ_self d) (fun i => Nat.lt_succ_of_lt (h i))
    have s : set ρ d x ∘ push d v = push x (ρ ∘ v) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [Formula.set]
      | succ j => simp [Formula.set,Nat.ne_of_lt (h j)]
    rw [ih _ _ le, s, true_and]

theorem name_free (p : Form n) (v : Fin n → Nat) (d x : Nat) (h : ∀ i, x ≠ v i) :
    (name p v d).occurs x = false := by
  induction p generalizing d with
  | eq | mem => simp [name,occurs,h]
  | neg _ ih => exact ih _ _ h
  | and p q ih jh => simp [name,conj,occurs,ih _ _ h,jh _ _ h]
  | ex p ih =>
    by_cases e : x = d
    · simp [name,ex,occurs,e]
    have a : ∀ j, x ≠ push d v j := push_range (D := fun z => x ≠ z) e h
    simp [name,ex,occurs,ih _ _ a]

def unary (p : Form 1) : Formula := name p (fun _ => 0) 1

theorem unary_closed (p : Form 1) (x : Nat) (hx : x ≠ 0) : (unary p).occurs x = false :=
  name_free _ _ _ _ (fun _ => hx)

theorem unary_eval (r : U → U → Prop) (p : Form 1) (ρ : Nat → U) :
    holds r ρ (unary p) ↔ eval r (fun _ => True) p (fun _ => ρ 0) :=
  name_eval r p (fun _ => 0) 1 (fun _ => Nat.zero_lt_one) ρ

end Sat
end LTF.C
