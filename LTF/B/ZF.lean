import LTF.B.Syntax

namespace LTF.B

namespace ZFHelpers

open Fm

def andF (a b : Fm) : Fm := .neg (.imp a (.neg b))
def orF (a b : Fm) : Fm := .imp (.neg a) b
def iffF (a b : Fm) : Fm := andF (.imp a b) (.imp b a)
def exF (x : Nat) (a : Fm) : Fm := .neg (.all x (.neg a))

/-- Strict upper bound on all variable indices, including bound ones. -/
def span : Fm → Nat
  | .eq x y | .mem x y => max x y + 1
  | .neg a => span a
  | .imp a b => max (span a) (span b)
  | .all x a => max (x + 1) (span a)

theorem above {p : Fm} {i : Nat} (h : span p ≤ i) : p.free i = false := by
  induction p with
  | eq x y | mem x y =>
    simp only [span] at h
    have hx : i ≠ x := by omega
    have hy : i ≠ y := by omega
    simp [free, hx, hy]
  | neg a ha => exact ha h
  | imp a b ha hb =>
    simp only [span] at h
    simp [free, ha (by omega), hb (by omega)]
  | all x a ha =>
    simp only [span] at h
    simp [free, ha (by omega)]

/-- Bind just the free variables with indices below n, in numerical order. -/
def bindBelow (p : Fm) : Nat → Fm
  | 0 => p
  | n+1 => if p.free n then .all n (bindBelow p n) else bindBelow p n

theorem bindBelow_free (p : Fm) (n v : Nat) :
    (bindBelow p n).free v = (decide (n ≤ v) && p.free v) := by
  induction n with
  | zero => simp [bindBelow]
  | succ n ih =>
    by_cases h : n = v
    · subst v
      cases g : p.free n <;> simp [bindBelow, free, g, ih]
    · have h' : v ≠ n := Ne.symm h
      have e : n+1 ≤ v ↔ n ≤ v := by omega
      cases g : p.free n <;> simp [bindBelow, free, g, ih, h', e]

def close (p : Fm) : Fm := bindBelow p (span p)

@[simp] theorem close_free (p : Fm) (v : Nat) : (close p).free v = false := by
  rw [close, bindBelow_free]
  by_cases h : span p ≤ v
  · simp [above h]
  · simp [h]

end ZFHelpers

open ZFHelpers

/-- x has no elements. -/
def emptyAt (x : Nat) : Fm :=
  let z := if x = 7 then 8 else 7
  .all z (.neg (.mem z x))

/-- y is the von Neumann successor of x. -/
def succAt (x y : Nat) : Fm :=
  let z := if x = 7 ∨ y = 7 then x+y+8 else 7
  .all z (iffF (.mem z y) (orF (.mem z x) (.eq z x)))

@[simp] theorem emptyAt_free {v x : Nat} (h : v ≠ x) :
    (emptyAt x).free v = false := by
  unfold emptyAt
  generalize (if x = 7 then 8 else 7) = z
  by_cases hz : v = z <;> simp [Fm.free, h, hz]

@[simp] theorem succAt_free {v x y : Nat} (h : v ≠ x) (j : v ≠ y) :
    (succAt x y).free v = false := by
  unfold succAt
  generalize (if x = 7 ∨ y = 7 then x+y+8 else 7) = z
  by_cases hz : v = z <;> simp [Fm.free, h, j, hz, iffF, andF, orF]

namespace ZFHelpers

/-- ∀A ∃B ∀x (x∈B ↔ x∈A ∧ p(x)). All other free variables are parameters. -/
def separation (p : Fm) : Fm :=
  let A := span p + 2
  let B := A + 1
  .all A (exF B (.all 0 (iffF (.mem 0 B) (andF (.mem 0 A) p))))

/-- ∃y (p(x,y) ∧ ∃t (t=y ∧ ∀y (p(x,y) → y=t))).
The inner y shadows the outer y. This avoids all renaming of the matrix. -/
def uniqueOutput (p : Fm) : Fm :=
  let t := span p + 4
  exF 1 (andF p (exF t (andF (.eq t 1) (.all 1 (.imp p (.eq 1 t))))))

/-- ∀A ((∀x∈A ∃!y p(x,y)) → ∃B ∀y (y∈B ↔ ∃x∈A p(x,y))). -/
def replacement (p : Fm) : Fm :=
  let A := span p + 2
  let B := A + 1
  .all A (.imp
    (.all 0 (.imp (.mem 0 A) (uniqueOutput p)))
    (exF B (.all 1 (iffF (.mem 1 B) (exF 0 (andF (.mem 0 A) p))))))

private theorem noeq {x y : Nat} (h : x ≠ y) : (x == y) = false := by simp [h]

theorem separation_free (p : Fm) (v : Nat) :
    (separation p).free v = ((v != 0) && p.free v) := by
  by_cases ha : v = span p + 2
  · subst v
    simp [separation, exF, Fm.free, above (p := p) (i := span p + 2) (by omega)]
  by_cases hb : v = span p + 2 + 1
  · subst v
    simp [separation, exF, Fm.free, above (p := p) (i := span p + 2 + 1) (by omega)]
  cases hx : (v == 0) <;>
    simp [separation, exF, Fm.free, iffF, andF, bne, noeq ha, noeq hb, hx]

theorem replacement_free (p : Fm) (v : Nat) :
    (replacement p).free v = ((v != 0) && (v != 1) && p.free v) := by
  by_cases ha : v = span p + 2
  · subst v
    simp [replacement, Fm.free, above (p := p) (i := span p + 2) (by omega)]
  by_cases hb : v = span p + 2 + 1
  · subst v
    simp [replacement, uniqueOutput, exF, andF, Fm.free,
      above (p := p) (i := span p + 2 + 1) (by omega)]
  by_cases hx : v = 0
  · subst v
    simp [replacement, uniqueOutput, exF, andF, iffF, Fm.free]
  by_cases hy : v = 1
  · subst v
    simp [replacement, uniqueOutput, exF, andF, iffF, Fm.free]
  cases ht : (v == span p + 4) <;>
    simp [replacement, uniqueOutput, exF, andF, iffF, Fm.free, bne,
      noeq ha, noeq hb, noeq hx, noeq hy, ht]

end ZFHelpers

/-- A certificate names a fixed axiom or supplies the *matrix* of a scheme. -/
inductive ZAx where
  | ext | empty | pair | union | power | infinity | foundation
  | sep (p : Fm) | repl (p : Fm)
  deriving DecidableEq, Repr

/-- Pure ZF, with no choice principle. Variables 0 and 1 serve as x and y
in replacement. Separation uses 0 as x. Parameter lists need not be consecutive. -/
def ZAx.form : ZAx → Fm
  | .ext => .all 0 (.all 1 (.imp (.all 2 (iffF (.mem 2 0) (.mem 2 1))) (.eq 0 1)))
  | .empty => exF 0 (emptyAt 0)
  | .pair => .all 0 (.all 1 (exF 2
      (.all 3 (iffF (.mem 3 2) (orF (.eq 3 0) (.eq 3 1))))))
  | .union => .all 0 (exF 1 (.all 2
      (iffF (.mem 2 1) (exF 3 (andF (.mem 3 0) (.mem 2 3))))))
  | .power => .all 0 (exF 1 (.all 2
      (iffF (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0))))))
  | .infinity => exF 6 (andF (exF 4 (andF (emptyAt 4) (.mem 4 6)))
      (.all 4 (.imp (.mem 4 6) (exF 5 (andF (succAt 4 5) (.mem 5 6))))))
  | .foundation => .all 0 (.imp (.neg (emptyAt 0))
      (exF 1 (andF (.mem 1 0) (.all 2 (.imp (.mem 2 1) (.neg (.mem 2 0)))))))
  | .sep p => close (separation p)
  | .repl p => close (replacement p)

@[simp] theorem ZAx.closed (z : ZAx) (v : Nat) : z.form.free v = false := by
  cases z with
  | sep p | repl p => exact close_free _ _
  | _ =>
    simp [form, emptyAt, succAt, orF, iffF, andF, exF, Fm.free]
    <;> grind

end LTF.B
