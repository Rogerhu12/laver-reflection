import LTF.UG2.Arity.RelInduction

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelClauses.lean. -/
/-! Read all five clauses at each structure in the same variable convention.
Only bound variables are changed by the conversion. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace RelSyntax

def validPair (s t d v : Nat) := conj (Tuple.maps s 100 d) (padded s t d v)
def reading (s t d v r u p q : Nat) := all s (all t
  (imp (validPair s t d v) (iff (query r p s) (query u q t))))
def leftAt (p q : Nat) := reading 104 74 30 84 102 72 p q
def rightAt (p q : Nat) := reading 105 75 91 85 103 73 p q
def indexed (n k : Nat) := conj (mem 54 n) (conj (mem 55 n) (binary k 56 54 55))
def lookup (s : Nat) (a : Formula) := ex 45 (ex 46
  (conj (query s 54 45) (conj (query s 55 46) a)))
def atomRule (s n r k : Nat) (a : Formula) :=
  three (imp (indexed n k) (iff (query r 56 s) (lookup s a)))
def negativeRule (s f r : Nat) :=
  all 54 (all 56 (imp (denial f) (iff (query r 56 s) (neg (query r 54 s)))))
def arrowRule (s f r : Nat) :=
  three (imp (arrow f) (iff (query r 56 s) (imp (query r 54 s) (query r 55 s))))
def off (s t i : Nat) := all 36 (all 37 (imp
  (conj (neg (eq 36 i)) (query s 36 37)) (query t 36 37)))
def update (s t i n v : Nat) := conj (Tuple.maps t n v) (off s t i)
def quantify (s i n v r p : Nat) := all 48 (imp (update s 48 i n v) (query r p 48))
def allRule (s n f v r : Nat) :=
  three (imp (universal n f) (iff (query r 56 s) (quantify s 54 n v r 55)))
def clauses (s n f v r : Nat) := conj (atomRule s n r 0 (eq 45 46))
  (conj (atomRule s n r 1 (mem 45 46)) (conj (negativeRule s f r)
    (conj (arrowRule s f r) (allRule s n f v r))))
def laws (n f v r : Nat) := all 47 (imp (Tuple.maps 47 n v) (clauses 47 n f v r))

def leftLaws : Rule left (imp (Tuple.maps 104 100 30) (clauses 104 100 101 30 102)) := by
  have h : Seq [left] left := Seq.top
  have a : Seq [left] (laws 100 101 30 102) := convert h.second (by decide +kernel)
  exact (a.inst 104 (by decide +kernel)).intro.proof

def rightLaws : Rule right (imp (Tuple.maps 105 100 91) (clauses 105 100 101 91 103)) := by
  have h : Seq [right] right := Seq.top
  have a : Seq [right] (laws 100 101 91 103) := convert h.second (by decide +kernel)
  exact (a.inst 105 (by decide +kernel)).intro.proof

def bigLeftLaws : Rule bigLeft (imp (Tuple.maps 74 70 84) (clauses 74 70 71 84 72)) := by
  have h : Seq [bigLeft] bigLeft := Seq.top
  have a : Seq [bigLeft] (laws 70 71 84 72) := convert h.second (by decide +kernel)
  exact (a.inst 74 (by decide +kernel)).intro.proof

def bigRightLaws : Rule bigRight (imp (Tuple.maps 75 70 85) (clauses 75 70 71 85 73)) := by
  have h : Seq [bigRight] bigRight := Seq.top
  have a : Seq [bigRight] (laws 70 71 85 73) := convert h.second (by decide +kernel)
  exact (a.inst 75 (by decide +kernel)).intro.proof

def grammarHere {Γ : List Formula} (d : Seq Γ comparisonData) : Seq Γ (grammar 70 71) :=
  (Seq.mp.liftTree grammarBig).mp d.second.second.second.second.first

def pairExists := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)

def binaryExists (k : Nat) : Tree (all 54 (all 55 (ex 56 (binary k 56 54 55)))) := by
  have a : Seq [] (ex 14 (op 14 54 55)) :=
    convert (((Seq.mp.liftTree pairExists).inst 54 (by decide)).inst 55 (by decide)) (by decide)
  have b : Seq [] (ex 56 (op 56 15 14)) :=
    convert (((Seq.mp.liftTree pairExists).inst 15 (by decide)).inst 14 (by decide)) (by decide)
  have u : Seq [] (ex 15 (SyntaxTags.label k)) := ⟨SyntaxTags.labelExists k⟩
  have z : Seq [] (ex 56 (binary k 56 54 55)) := by
    apply Seq.obtainEx a _ (clearSlots (by decide)) (by simp [ex,occurs,binary])
    apply Seq.obtainEx u.weak _ (clearSlots (by decide)) (by simp [ex,occurs,binary,tag,op,
      conj,Restriction.unordered,Formula.iff])
    apply Seq.obtainEx b.weak.weak _ _ (by simp [ex,occurs])
    · exact Seq.witness 56 (Seq.witness 14 (Seq.pair Seq.top.weak.weak
        (Seq.witness 15 (Seq.pair Seq.top.weak Seq.top))))
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · rw [SyntaxTags.label,OpenB.read,← occurs_toB,roundtrip]
        exact (B.ArithGraph.numeral k (15 : Fin 16)).bounded 56 (by decide)
      · obtain rfl := List.mem_singleton.mp m
        decide
  exact Tree.generalize 54 (Tree.generalize 55 z.proof)

def chainRead {Γ : List Formula} {p q r : Formula} (a : Seq Γ (iff p q))
    (b : Seq Γ (iff q r)) : Seq Γ (iff p r) :=
  Seq.pair (Seq.intro (b.first.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.second.weak.mp Seq.top)))

def flipRead {Γ : List Formula} {p q : Formula} (a : Seq Γ (iff p q)) : Seq Γ (iff q p) :=
  Seq.pair a.second a.first

end RelSyntax
end LTF.UG2.Arity
