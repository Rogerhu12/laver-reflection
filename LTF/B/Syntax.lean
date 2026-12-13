import Std

namespace LTF.B

/-- Pure set formulas with variables indexed by natural numbers. -/
inductive Fm where
  | eq (x y : Nat)
  | mem (x y : Nat)
  | neg (a : Fm)
  | imp (a b : Fm)
  | all (x : Nat) (a : Fm)
  deriving DecidableEq, Repr

namespace Fm

/-- Test free occurrence, ignoring all occurrences shadowed by a binder. -/
def free (v : Nat) : Fm → Bool
  | eq x y | mem x y => (v == x) || (v == y)
  | neg a => free v a
  | imp a b => free v a || free v b
  | all x a => (v != x) && free v a

/-- Free-for test for replacing the free variable x by y. -/
def safe (x y : Nat) : Fm → Bool
  | eq .. | mem .. => true
  | neg a => safe x y a
  | imp a b => safe x y a && safe x y b
  | all z a => (z == x) || (((z != y) || !(free x a)) && safe x y a)

/-- Syntactic substitution used with a free-for side condition. -/
def sub (x y : Nat) : Fm → Fm
  | eq i j => eq (if i = x then y else i) (if j = x then y else j)
  | mem i j => mem (if i = x then y else i) (if j = x then y else j)
  | neg a => neg (sub x y a)
  | imp a b => imp (sub x y a) (sub x y b)
  | all z a => all z (if z = x then a else sub x y a)

@[simp] theorem safe_self (x : Nat) (a : Fm) : a.safe x x = true := by
  induction a with
  | all z a ih => by_cases h : z = x <;> simp [safe, ih, h]
  | _ => simp_all [safe]

@[simp] theorem sub_self (x : Nat) (a : Fm) : a.sub x x = a := by
  induction a <;> simp_all [sub]

end Fm
end LTF.B
