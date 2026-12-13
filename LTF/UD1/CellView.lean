import LTF.UD1.Views

/-! A cell in the five-slot environment, factored at the exact operand
positions of ArithGraph.value. In particular the old code is never
rewritten when a new presentation of a row, column, or output is used. -/
namespace LTF.UD1.View
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

abbrev TermView := Nat → Formula

def lit (k z : Nat) := read (B.ArithGraph.numeral k (⟨z%220, Nat.mod_lt _ (by decide)⟩ : Fin 220))
def slot (j : Nat) : Fin 220 := ⟨j%220, Nat.mod_lt _ (by decide)⟩

def op (i : Nat) (g : B.ArithGraph.Ternary) (a b : TermView) : TermView :=
  fun z => node i (a i) (b (i+1)) (read (g (slot i) (slot (i+1)) (slot z)))

/-- Keep each operation's own bound names so the variable-only version
is definitionally the checker formula. -/
def calc (k : Nat) (g : B.ArithGraph.Ternary) (a b : TermView) : TermView :=
  fun z => node k (a k) (b (k+1)) (read (g (⟨k%(k+2), Nat.mod_lt _ (by omega)⟩ : Fin (k+2))
    (Fin.last (k+1)) ⟨z%(k+2), Nat.mod_lt _ (by omega)⟩))

def test (k : Nat) (r : Nat → Nat → Formula) (a b : TermView) :=
  node k (a k) (b (k+1)) (r k (k+1))

open LTF.B.ArithGraph (addition multiplication exponentiation)

def radix (k : Nat) (d : TermView) := calc k addition d (lit 1)
def scale (k : Nat) (d a b : TermView) := calc k exponentiation (radix (k+2) d)
  (calc (k+2) addition b (calc (k+4) multiplication d a))

def rhs (d a b x : TermView) := calc 164 addition (eq 161)
  (calc 166 multiplication (scale 168 d a b)
    (calc 168 addition x (calc 170 multiplication (radix 172 d) (eq 160))))

def nt (i : Nat) := read (B.ArithGraph.natural (slot i))
def cell (d a b x : TermView) :=
  conj (test 160 mem x (radix 162 d))
    (guarded 160 (nt 160) (conj (test 161 mem (eq 160) (calc 163 addition (eq 2) (lit 1)))
      (guarded 161 (nt 161) (conj (test 162 mem (eq 161) (scale 164 d a b))
        (test 162 eq (eq 2) (rhs d a b x))))))

def entry (a b x : Nat) := cell (eq 70) (eq a) (eq b) (eq x)
example : entry 120 121 122 = digit := rfl

variable {h : Formula} {a b x d a' b' x' d' : TermView}

def Clear (h : Formula) := ∀ k : Nat, 160 ≤ k → k ≤ 173 → h.occurs k = false
abbrev Sub (h : Formula) (a b : TermView) :=
  ∀ k : Nat, 160 ≤ k → k ≤ 173 → Map h (a k) (b k)

def reflSub (a : TermView) : Sub h a a := fun _ _ _ => same _

def applyCell (f : Clear h) (sd : Sub h d d') (sa : Sub h a a') (sb : Sub h b b')
    (sx : Sub h x x') : Map h (cell d a b x) (cell d' a' b' x') := by
  have j (i : Nat) (u : 160 ≤ i) (v : i ≤ 172) {p q r s : Formula}
      (a : Map h p q) (b : Map h r s) (t : Formula) :=
    join i (f i u (by omega)) (f (i+1) (by omega) (by omega)) a b t
  have m : Map h (scale 164 d a b 163) (scale 164 d' a' b' 163) :=
    j 164 (by decide) (by decide)
      (j 166 (by decide) (by decide) (sd 166 (by decide) (by decide)) (same _) _)
      (j 166 (by decide) (by decide) (sb 166 (by decide) (by decide))
        (j 168 (by decide) (by decide) (sd 168 (by decide) (by decide))
          (sa 169 (by decide) (by decide)) _) _) _
  have n : Map h (scale 168 d a b 166) (scale 168 d' a' b' 166) :=
    j 168 (by decide) (by decide)
      (j 170 (by decide) (by decide) (sd 170 (by decide) (by decide)) (same _) _)
      (j 170 (by decide) (by decide) (sb 170 (by decide) (by decide))
        (j 172 (by decide) (by decide) (sd 172 (by decide) (by decide))
          (sa 173 (by decide) (by decide)) _) _) _
  have e : Map h (rhs d a b x 163) (rhs d' a' b' x' 163) :=
    j 164 (by decide) (by decide) (same _)
      (j 166 (by decide) (by decide) n
        (j 168 (by decide) (by decide) (sx 168 (by decide) (by decide))
          (j 170 (by decide) (by decide)
            (j 172 (by decide) (by decide) (sd 172 (by decide) (by decide)) (same _) _)
            (same _) _) _) _) _
  exact pair
    (j 160 (by decide) (by decide) (sx 160 (by decide) (by decide))
      (j 162 (by decide) (by decide) (sd 162 (by decide) (by decide)) (same _) _) _)
    (guard 160 (f 160 (by decide) (by decide)) _ (pair (same _)
      (guard 161 (f 161 (by decide) (by decide)) _ (pair
        (j 162 (by decide) (by decide) (same _) m _)
        (j 162 (by decide) (by decide) (same _) e _)))))

#print axioms applyCell
end LTF.UD1.View
