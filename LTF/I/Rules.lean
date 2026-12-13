import LTF.B.NumRule
import LTF.A.Reflection

/-!
Finite programs for the two binary relations in reflection. Atoms are
B nodes. Zero is the empty Horn premise, tag 1 is B's pair of numerals
and tag 2 pairs two conclusions. Formula codes are data inside atoms.
-/
namespace LTF.I.Program
open Laver.Arith
open LTF.B.Internal

variable {n : Nat}
abbrev T := Term 10

def fact (h : T) : Clause := ⟨10, .num 0, .num 0, h⟩
def one (a h : T) : Clause := ⟨10, a, .num 0, h⟩
def two (a b h : T) : Clause := ⟨10, a, b, h⟩
def both (a b : T) := nodeT 2 [a,b]
def three (a b c h : T) := two (both a b) c h
def four (a b c d h : T) := two (both a b) (both c d) h

def core : List Clause :=
  [seedNum, stepNum, two (.var 0) (.var 1) (both (.var 0) (.var 1))]

def eqF (a b : T) := nodeT 0 [a,b]
def memF (a b : T) := nodeT 1 [a,b]
def negF (a : T) := nodeT 2 [a]
def impF (a b : T) := nodeT 3 [a,b]
def allF (i a : T) := nodeT 4 [i,a]
def andF (a b : T) := negF (impF a (negF b))
def iffF (a b : T) := andF (impF a b) (impF b a)
def exF (i a : T) := negF (allF i (negF a))

def atom (cs : List Clause) (tag : Nat) (x y : Term n) : Form n :=
  Horn.prov cs (nodeT tag [x,y])

theorem atom_sub (cs : List Clause) (tag : Nat) (x y : Term n) {m} (s : Sub n m) :
    (atom cs tag x y).sub s = atom cs tag (x.sub s) (y.sub s) := by
  rw [atom, Horn.sub_prov]
  rfl

theorem atom_spec (cs : List Clause) (tag : Nat) (x y : Term n) (ρ : Env n) :
    (atom cs tag x y).eval ρ ↔ Horn.Derivation cs (B.node tag [x.eval ρ,y.eval ρ]) :=
  Horn.prov_iff_derivation ρ cs _

end LTF.I.Program
