import LTF.UD1.CellTerms
import LTF.UD1.Append

/-! D08. Build a complete new query. The upper bound on the quotient
is kept. The old code may serve as remainder at the final position. -/
set_option maxRecDepth 8192

namespace LTF.UD1.CellWrite
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Radix (add mul pow)
open Iteration (N fresh give)

def common := conj digitBaseData (conj (pow 134 128 136) (add 137 124 126))
def guards (r : Nat) := conj (N 125) (conj (N r)
  (conj (mem 122 134) (conj (mem 125 126) (mem r 136))))
def equations (r : Fin 160) := conj (mul 134 125 132) (conj (add 122 132 133)
  (conj (mul 136 133 138) (add r 138 137)))
def dataAt (r : Fin 160) := conj common (conj (guards r) (equations r))


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def inputs := conj boundScaleIndexData (dataAt 129)
private def nQ := OpenB.read (B.ArithGraph.natural (125 : Fin 161))
private def nR := OpenB.read (B.ArithGraph.natural (129 : Fin 162))
private def atoms := conj quotientTerm (conj digitTerm
  (conj nQ (conj nR (conj remainderTerm equationTerm))))

private def form : Rule inputs atoms := by
  have h : Seq [inputs] inputs := Seq.top
  have c := h.second.first
  have g := h.second.second.first
  have e := h.second.second.second
  have d := (Seq.mp.liftTree digitTermIntro).mp (Seq.pair c.first g.second.second.first)
  have q := (Seq.mp.liftTree quotientTermIntro).mp
    (Seq.pair (Seq.pair c.first.first c.second.second) g.second.second.second.first)
  have s := Seq.pair c.first (Seq.pair h.first c.second.first)
  have r := (Seq.mp.liftTree remainderTermIntro).mp (Seq.pair s g.second.second.second.second)
  have v := Seq.pair (Seq.pair c.first e.first) e.second.first
  have t := (Seq.mp.liftTree equationTermIntro).mp
    (Seq.pair (Seq.pair s (Seq.pair v e.second.second.first)) e.second.second.second)
  have a : Seq [inputs] nQ := Alpha.convert g.first (by decide +kernel)
  have b : Seq [inputs] nR := Alpha.convert g.second.first (by decide +kernel)
  exact (Seq.pair q (Seq.pair d (Seq.pair a (Seq.pair b (Seq.pair r t))))).intro.proof

private def body (r : Nat) := (Append.atNew.change 160 125).change 161 r

private theorem terms : atoms = body 129 := by decide +kernel

def atAddress : Rule (conj PackingPrefix.address (dataAt 129)) (body 129) := by
  rw [← terms]
  let H := conj PackingPrefix.address (dataAt 129)
  have h : Seq [H] H := Seq.top
  have d : Seq [H] atoms := by
    apply Seq.obtainEx h.first _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree form).mp (Seq.pair Seq.top h.second.weak)
  exact d.intro.proof

def earlier : Rule (conj PackingPrefix.address (dataAt 129)) Append.writtenAt := by
  let H := conj PackingPrefix.address (dataAt 129)
  have t : Seq [H] (body 129) := ⟨atAddress⟩
  have w : Seq [H] (ex 161 (Append.atNew.change 160 125)) :=
    give 129 t (by decide +kernel) (by decide +kernel)
  have u : Seq [H] Append.writtenAt := give 125 w (by decide +kernel) (by decide +kernel)
  exact u.intro.proof

private def lastData := conj PackingPrefix.address (dataAt 2)

private def atLast : Rule lastData ((Append.atNew.change 161 2).change 160 125) := by
  have h : Seq [] (imp lastData ((Append.atNew.change 161 2).change 160 125)) :=
    exactAt ((Seq.mp.liftTree (Tree.generalize 129 atAddress)).inst 2 (by decide +kernel)) (by decide +kernel)
  exact h.proof

def last : Rule (conj (vacuous 125) lastData) Append.lastWitness := by
  let H := conj (vacuous 125) lastData
  have h : Seq [H] H := Seq.top
  have t := (Seq.mp.liftTree atLast).mp h.second
  have w : Seq [H] Append.lastWitness :=
    give 125 (Seq.pair h.first t) (by decide +kernel) (by decide +kernel)
  exact w.intro.proof

#print axioms earlier
#print axioms last

end LTF.UD1.CellWrite
