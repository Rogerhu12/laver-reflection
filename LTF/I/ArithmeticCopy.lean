import LTF.I.Range
import LTF.I.Prefix
import LTF.B.Sound

/-! Ordinary arithmetic in a relational structure. The copy of Nat must
exhaust the natural-number predicate. No hypothesis is made on the
values of the binary graphs when an input is outside that copy. -/
namespace LTF.I.Translate
open B.Fm
universe u
variable {U : Type u}

def graph (op : B.ArithGraph.Ternary) := (op (j := 3) 0 1 2).body

def Computes (r : U → U → Prop) (ν : Nat → U) (op : B.ArithGraph.Ternary)
    (f : Nat → Nat → Nat) : Prop :=
  ∀ (s : Nat → U) (a b : Nat), s 0 = ν a → s 1 = ν b →
    (Holds r s (graph op) ↔ s 2 = ν (f a b))

structure Copy (U : Type u) where
  mem : U → U → Prop
  ν : Nat → U
  inject : ∀ {x y}, ν x = ν y → x = y
  order : ∀ x y, mem (ν x) (ν y) ↔ x < y
  natural : ∀ s, Holds mem s (B.ArithGraph.natural (m := 1) 0).body ↔ ∃ n, s 0 = ν n
  zero : ∀ y, B.IsNum mem 0 y ↔ y = ν 0
  succ : ∀ n y, B.IsSucc mem (ν n) y ↔ y = ν (n+1)
  plus : Computes mem ν B.ArithGraph.addition Nat.add
  times : Computes mem ν B.ArithGraph.multiplication Nat.mul
  power : Computes mem ν B.ArithGraph.exponentiation (fun x y => x ^ y)

namespace Copy
variable (C : Copy U) {d : Nat} {s : Nat → U} {a : A.Env d}

def Align (a : A.Env d) (s : Nat → U) : Prop :=
  ∀ (i : Fin d) (l : Nat), d = l + (i.val + 1) → s (l+3) = C.ν (a i)

theorem keep (h : C.Align a s) {j : Nat} (hj : d ≤ j) (x : U) :
    C.Align a (setAt s (j+3) x) := by
  intro i l e
  have ne : l+3 ≠ j+3 := by omega
  exact (ite_eq_right ne).trans (h i l e)

theorem push (h : C.Align a s) (x : Nat) :
    C.Align (d := d+1) (Fin.cases x a) (setAt s (d+3) (C.ν x)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro l hl
    change d+1 = l+(0+1) at hl
    have : l = d := by omega
    subst l
    exact ite_eq_left rfl
  · intro l hl
    change d+1 = l+(j.val+1+1) at hl
    have ne : l+3 ≠ d+3 := by omega
    exact (ite_eq_right ne).trans (h j l (by omega))

-- The following constructors mirror Program.exF, andF and localize.
def both (p q : B.Fm) := B.Fm.neg (.imp p (.neg q))
def someAt (i : Nat) (p : B.Fm) := B.Fm.neg (.all i (.neg p))
def bindName (i x : Nat) (p : B.Fm) := someAt i (both (.eq i x) p)
def number (x : Nat) := bindName 0 x (B.ArithGraph.natural (m := 1) 0).body

theorem andSat (s : Nat → U) (p q : B.Fm) :
    Holds C.mem s (both p q) ↔ Holds C.mem s p ∧ Holds C.mem s q :=
  B.holds_andF p q

theorem exSat (s : Nat → U) (i : Nat) (p : B.Fm) :
    Holds C.mem s (someAt i p) ↔ ∃ x, Holds C.mem (setAt s i x) p :=
  B.holds_exF i p

theorem bindSat (s : Nat → U) {i x : Nat} (ne : x ≠ i) (p : B.Fm) :
    Holds C.mem s (bindName i x p) ↔ Holds C.mem (setAt s i (s x)) p := by
  simp only [bindName, exSat, andSat, Holds]
  have same (v : U) : setAt s i v x = s x := ite_eq_right ne
  have here (v : U) : setAt s i v i = v := ite_eq_left rfl
  simp only [same, here, exists_eq_left]

theorem numberSat (s : Nat → U) (d : Nat) :
    Holds C.mem s (number (d+3)) ↔ ∃ n, s (d+3) = C.ν n := by
  rw [number, C.bindSat s (x := d+3) (i := 0) (by omega), C.natural]
  simp only [setAt, ↓reduceIte]

theorem opSat {op : B.ArithGraph.Ternary} {f : Nat → Nat → Nat}
    (hf : Computes C.mem C.ν op f) (s : Nat → U) (j z a b : Nat)
    (hz : 3 ≤ z) (ha : s (j+3) = C.ν a) (hb : s (j+1+3) = C.ν b) :
    Holds C.mem s (bindName 0 (j+3) (bindName 1 (j+1+3) (bindName 2 z (graph op)))) ↔
      s z = C.ν (f a b) := by
  rw [C.bindSat s (x := j+3) (i := 0) (by omega),
    C.bindSat _ (x := j+1+3) (i := 1) (by omega), C.bindSat _ (x := z) (i := 2) (by omega)]
  simp only [setAt, ite_eq_right (show j+1+3 ≠ 0 by omega), ite_eq_right (show z ≠ 0 by omega),
    ite_eq_right (show z ≠ 1 by omega)]
  exact hf _ a b ha hb

end Copy
end LTF.I.Translate
