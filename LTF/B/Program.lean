import LTF.B.Theory

namespace LTF.B

/-- Finite formula templates. The only varying leaf is the numeral graph
at the current iteration index. This is compiler syntax, never a new predicate in ZF. -/
inductive X where
  | lit (a : Fm)
  | num (v : Nat)
  | neg (a : X)
  | imp (a b : X)
  | all (v : Nat) (a : X)
  deriving Repr

namespace X

def eval (k : Nat) : X → Fm
  | lit a => a
  | num v => nm k v
  | neg a => .neg (a.eval k)
  | imp a b => .imp (a.eval k) (b.eval k)
  | all v a => .all v (a.eval k)

def rigid : X → Bool
  | lit _ => true
  | num _ => false
  | neg a | all _ a => a.rigid
  | imp a b => a.rigid && b.rigid

theorem frozen {a : X} (h : a.rigid = true) (k : Nat) : a.eval k = a.eval 0 := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg _ ih | all _ _ ih => simp only [eval, ih h]
  | imp _ _ i j =>
    rw [rigid, Bool.and_eq_true] at h
    simp only [eval, i h.1, j h.2]

def occurs (v : Nat) : X → Bool
  | lit a => a.free v
  | num w => v == w
  | neg a => occurs v a
  | imp a b => occurs v a || occurs v b
  | all w a => (v != w) && occurs v a

theorem fresh (v k : Nat) (a : X) (h : a.occurs v = false) :
    (a.eval k).free v = false := by
  induction a with
  | lit => exact h
  | num w => exact nm_free k w v (by simpa [occurs] using h)
  | neg a i => exact i h
  | imp a b i j =>
    simp only [occurs, Bool.or_eq_false_iff] at h
    simp only [eval, Fm.free, i h.1, j h.2, Bool.or_self]
  | all w a i =>
    by_cases e : v = w
    · simp [eval, Fm.free, e]
    · simp only [occurs, bne_iff_ne.mpr e, Bool.true_and] at h
      simp [eval, Fm.free, i h]

def ex (v : Nat) (a b : X) := neg (all v (imp a (neg b)))
def nxt (v : Nat) := ex (1-v) (num (1-v)) (lit (succAt (1-v) v))
def goal (s : Unary) := ex 0 (num 0) (lit s.body)
def two (e : Unary) := ex 0 (ex 1 (nxt 1) (lit (succAt 1 0))) (lit e.body)

@[simp] theorem eval_nxt (k v : Nat) : (nxt v).eval k = nm (k+1) v := by
  rw [nm]; rfl
@[simp] theorem eval_goal (s : Unary) (k : Nat) : (goal s).eval k = instanceAt s k := rfl
@[simp] theorem eval_two (e : Unary) (k : Nat) : (two e).eval k = instanceAt e (k+2) := rfl

/-- Inductive class test for finite ordinals. 3 is the inductive set,
4 and 5 are locally bound in its two closure conditions. -/
def base := lit (Fm.all 4 (.imp (emptyAt 4) (.mem 4 3)))
def step := lit (Fm.all 4 (.imp (.mem 4 3)
  (.all 5 (.imp (succAt 4 5) (.mem 5 3)))))
def member (v : Nat) := lit (Fm.mem v 3)
def natAt (v : Nat) := all 3 (imp base (imp step (member v)))
def natFm (v : Nat) := (natAt v).eval 0
theorem eval_nat (v k : Nat) : (natAt v).eval k = natFm v := rfl

def plusTwoNeg (e : Unary) := all 1 (imp (lit (succAt 0 1))
  (all 0 (imp (lit (succAt 1 0)) (neg (lit e.body)))))
def upperBody (e s : Unary) := imp (natAt 0) (imp (neg (plusTwoNeg e)) (lit s.body))
def upper (e s : Unary) := Fm.all 0 ((upperBody e s).eval 0)
theorem eval_upper (e s : Unary) (k : Nat) :
    (all 0 (upperBody e s)).eval k = upper e s := rfl

end X

open X

/-- A finite straight-line program. old v loads the previous proof register.
A constant leaf can hold a previously checked closed derivation. -/
inductive Plan where
  | const (p : Tape)
  | old (v : Nat)
  | selfInst (x : Nat) (a : X)
  | k (a b : X)
  | s (a b c : X)
  | c (a b : X)
  | dist (x : Nat) (a b : X)
  | mp (a b : X) (p q : Plan)
  | gen (x : Nat) (a : X) (p : Plan)
  deriving Repr

structure Reg where
  even : Tape
  odd : Tape

def Reg.get (r : Reg) (v : Nat) := if v = 0 then r.even else r.odd

def Plan.run (n : Nat) (r : Reg) : Plan → Tape
  | .const p => p
  | .old v => r.get v
  | .selfInst x a => single (.inst x x (a.eval n)) ((imp (all x a) a).eval n)
  | .k a b => single (.k (a.eval n) (b.eval n)) ((imp a (imp b a)).eval n)
  | .s a b d => single (.s (a.eval n) (b.eval n) (d.eval n))
      ((imp (imp a (imp b d)) (imp (imp a b) (imp a d))).eval n)
  | .c a b => single (.contra (a.eval n) (b.eval n))
      ((imp (imp (neg b) (neg a)) (imp a b)).eval n)
  | .dist x a b => single (.dist x (a.eval n) (b.eval n))
      ((imp (all x (imp a b)) (imp a (all x b))).eval n)
  | .mp a b p q => applyMP (p.run n r) (q.run n r) (a.eval n) (b.eval n)
  | .gen x a p => applyGen (p.run n r) x (a.eval n)

/-- Each constructor specifies one checkable compilation instruction.
The index is the output formula template. The initialisation phase (use=false)
cannot read an uninitialised register. -/
inductive Typed (use : Bool) : Plan → X → Prop where
  | const {p : Tape} {a : X} (h : check .zf p (a.eval 0) = true)
      (fixed : a.rigid = true) : Typed use (.const p) a
  | selfInst (v : Nat) (a : X) : Typed use (.selfInst v a) (imp (all v a) a)
  | old (v : Nat) (hv : v ≤ 1) (u : use = true) :
      Typed use (.old v) (imp (num v) (natAt v))
  | k (a b : X) : Typed use (.k a b) (imp a (imp b a))
  | s (a b c : X) :
      Typed use (.s a b c) (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  | c (a b : X) : Typed use (.c a b) (imp (imp (neg b) (neg a)) (imp a b))
  | dist (x : Nat) (a b : X) (h : a.occurs x = false) :
      Typed use (.dist x a b) (imp (all x (imp a b)) (imp a (all x b)))
  | mp {a b : X} {p q : Plan} : Typed use p (imp a b) → Typed use q a →
      Typed use (.mp a b p q) b
  | gen (x : Nat) {a : X} {p : Plan} : Typed use p a → Typed use (.gen x a p) (all x a)

def Inv (k : Nat) (r : Reg) : Prop :=
  ∀ v, v ≤ 1 → check .zf (r.get v) (.imp (nm k v) (natFm v)) = true

theorem Typed.correct {u : Bool} {p : Plan} {a : X} (h : Typed u p a)
    (n : Nat) (r : Reg) (ih : u = true → Inv n r) :
    check .zf (p.run n r) (a.eval n) = true := by
  induction h with
  | const h fixed => rw [frozen fixed n]; exact h
  | selfInst v a =>
    apply single_correct (o := .inst v v (a.eval n))
    simp [Origin.read, eval]
  | old v hv hu => exact ih hu v hv
  | k a b => exact single_correct (o := .k _ _) rfl
  | s a b c => exact single_correct (o := .s _ _ _) rfl
  | c a b => exact single_correct (o := .contra _ _) rfl
  | dist x a b h =>
    apply single_correct (o := .dist x (a.eval n) (b.eval n))
    simp only [Origin.read, fresh x n a h]; rfl
  | mp _ _ f g => exact applyMP_correct f g
  | gen x _ f => exact applyGen_correct x f

end LTF.B
