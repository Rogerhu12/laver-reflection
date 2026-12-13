import LTF.U1.Rules
import LTF.C.Readout.Bundle
import LTF.C.Readout.Half
import LTF.C.Readout.Witness

/-! All lengths here are objects of the ZF calculus. The image of the
generated orbit under an endomorphism gives a smaller induction problem. -/
namespace LTF.U1.Arithmetic
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open Descent (I edge)
open Stage (g mul elt)
open OpenB (read)

def halfTicket := ex 14 (ex 1 (conj First.ticket (ex 65 Half.output)))
def orbit := conj Bundle.facts halfTicket

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

/-- The first common index occupies 1 only inside the ticket. -/
def secondTraversal : Rule (conj Reduction.data First.statement) halfTicket := by
  let p := conj Reduction.data First.statement
  have h : Seq [p] p := Seq.top
  have d : Seq [p] halfTicket := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have t : Seq [First.ticket,ex 1 First.ticket,p] First.ticket := Seq.top
    have w := ((Seq.mp.liftTree Half.derive).mp h.first.weak.weak).mp t
    exact Seq.witness 14 (Seq.witness 1 (Seq.pair t w))
  exact d.intro.proof

def start : Rule Bundle.facts orbit := by
  have h : Seq [Bundle.facts] Bundle.facts := Seq.top
  have u := Seq.pair h.first h.second.second.second.first
  exact (Seq.pair h ((Seq.mp.liftTree secondTraversal).mp u)).intro.proof

def nat (i : Fin 160) := read (B.ArithGraph.natural i)
def pos (i : Nat) := ex 157 (conj (vacuous 157) (mem 157 i))
def le (i j : Nat) := imp (neg (mem i j)) (eq i j)
def twice (a b : Fin 160) := read (B.ArithGraph.addition a a b)
def pow2 (i j : Fin 160) := ex 158 (conj (read (B.ArithGraph.numeral 2 (158 : Fin 160)))
  (read (B.ArithGraph.exponentiation (158 : Fin 160) i j)))
def dyadic (d : Fin 160) := ex 156 (conj (nat 156) (pow2 156 d))

/-- E(0) = I and E(i+1) = Q(i). Only the first positive hit
is a length. Slot 14 in First.limit is its predecessor. -/
def left (i x : Nat) := imp (neg (conj (vacuous i) (eq x I)))
  (ex 150 (conj (succAt 150 i) (edge Orbit.Q 150 x)))
def lengthAt (p : Nat → Formula) (d : Fin 160) :=
  conj (nat d) (conj (pos d.val) (conj (p d.val)
    (all 151 (imp (mem 151 d.val) (imp (pos 151) (neg (p 151)))))))
def hit (i : Nat) := left i I
def rowHit (i : Nat) := ex 152 (conj (left i 152) (mul g 152 I))
def length := lengthAt hit 70
def period := lengthAt rowHit 71
def counted := conj orbit (conj length (conj period (le 71 70)))

/-- Use a relational graph on the orbit only. There is no demand
that the whole carrier be generated, or even finite. -/
def onOrbit (x : Nat) := OrbitClosure.hit x
def singleAt (f : Nat) := all 100 (imp (onOrbit 100)
  (ex 101 (conj (onOrbit 101) (conj (edge f 100 101)
    (all 102 (imp (edge f 100 102) (eq 101 102)))))))
def preserve (f : Nat) := all 100 (all 101 (all 102
  (imp (conj (onOrbit 100) (conj (onOrbit 101) (mul 100 101 102)))
    (all 103 (all 104 (all 105
      (imp (conj (edge f 100 103) (conj (edge f 101 104) (edge f 102 105)))
        (mul 103 104 105))))))))
def endo (f : Nat) := conj (singleAt f) (conj (edge f I I) (preserve f))
def mapped (f i : Nat) := ex 152 (conj (left i 152) (edge f 152 I))
def image (f : Nat) (d : Fin 160) := conj (endo f) (lengthAt (mapped f) d)
def nontrivial (d : Nat) := ex 154 (conj (mem 154 d) (pos 154))
def initial := ex 110 (conj (image 110 70) (edge 110 g g))
def halves := all 110 (all 111 (imp (image 110 111) (imp (nontrivial 111)
  (ex 112 (ex 113 (conj (image 112 113) (twice 113 111)))))))
def classified := all 110 (all 111 (imp (image 110 111) (dyadic 111)))
def liveImage (i f : Nat) (d : Fin 160) := conj (image f d)
  (ex 114 (conj (edge Right.P i 114) (conj (edge f g 114) (neg (eq 114 I)))))
def shorter := all 115 (imp (mem 115 0) (all 116 (imp (succAt 115 116)
  (all 110 (all 111 (imp (liveImage 115 110 111)
    (ex 112 (ex 113 (conj (liveImage 116 112 113)
      (ex 117 (conj (twice 113 117) (le 117 111))))))))))))
def firstRow := all 116 (imp (conj (vacuous 115) (conj (mem 115 0) (succAt 115 116)))
  (ex 112 (liveImage 116 112 71)))
def steps := conj (all 115 firstRow) shorter
def threshold := conj (pow2 0 72) (le 72 71)
def level := conj (Statement.inductiveAtZero.change 0 1)
  (conj Witness.positive (pow2 1 70))
def families := conj counted (conj initial halves)
def measured := conj families (conj classified steps)
def sized := conj measured (conj level threshold)

structure OrbitInputs where
  first : Rule orbit (ex 70 (conj orbit length))
  row : Rule (conj orbit length) (ex 71 counted)
  identity : Rule counted initial
  half : Rule counted halves
  classify : Rule families classified
  rowImage : Rule families (all 115 firstRow)
  shrink : Rule families shorter
  exponent : Rule measured (ex 1 (conj measured level))
  bound : Rule (conj measured level) (ex 72 sized)

def measure (a : OrbitInputs) : Rule counted measured :=
  cut (keep (both a.identity a.half)) (keep (both a.classify (both a.rowImage a.shrink)))

end LTF.U1.Arithmetic
