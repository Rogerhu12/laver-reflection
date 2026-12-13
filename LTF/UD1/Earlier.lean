import LTF.UD1.Relabel
import LTF.UD1.Growth

/-! D08. Reassemble an earlier digit of the updated code. Keep the
same address, digit, remainder and old code until the new quotient
and the new witnesses to the B-query have been obtained. -/
namespace LTF.UD1.Earlier
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open CellRead (add mul pow observation exposed)
open PackingPrefix (address)
open LTF.UD1.Append (writtenAt)
open Iteration (N fresh)

def before := conj (mem 128 4)
  (conj (pow 134 128 131) (conj (pow 134 4 136) (mul 136 123 138)))
def factors := conj (mul 134 149 150) (mul 131 150 138)
def factored := ex 149 (ex 150 factors)
def increase := conj (mul 134 149 150) (conj (mul 131 150 138) (add 2 138 137))
def source := conj addLaw (conj (nat 70) (conj (N 137) (conj (N 129)
  (conj (succAt 70 134) (conj address (conj (pow 134 128 131)
    (conj (mem 122 134) (conj (mem 129 131) (conj (oldAt 131) increase)))))))))

private def parameters := conj side (conj (nat 70) (conj (N 137)
  (conj (mem 128 4) (pow 134 4 136))))
private def writeStep := conj (mul 136 123 138) (add 2 138 137)
private def joint := conj (seen 131) (conj writeStep parameters)

private def assemble : Rule (conj factors joint) source := by
  let H := conj factors joint
  have h : Seq [H] H := Seq.top
  have d := h.second.first
  have p := h.second.second.second
  have a : Seq [H] increase := Seq.pair h.first.first
    (Seq.pair h.first.second h.second.second.first.second)
  have t := Seq.pair d.second.second.first (Seq.pair d.second.second.second.first
    (Seq.pair d.second.second.second.second a))
  have u := Seq.pair p.first.second.first (Seq.pair p.first.second.second
    (Seq.pair d.second.first t))
  exact (Seq.pair p.first.first.first (Seq.pair p.second.first
    (Seq.pair p.second.second.first (Seq.pair d.first u)))).intro.proof

private def write (update : Rule source writtenAt) :
    Rule (conj factored joint) writtenAt := by
  apply Edge.bind 149 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 150 (by decide +kernel) (by decide +kernel)
  exact cut assemble update

private def carry (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule joint writtenAt := by
  have h : Seq [joint] joint := Seq.top
  have p := h.second.second
  have a : Seq [joint] before := Seq.pair p.second.second.second.first
    (Seq.pair h.first.second.first (Seq.pair p.second.second.second.second h.second.first.first))
  have f := ((Seq.mp.liftTree factor).mp p.first.first).mp a
  exact ((Seq.mp.liftTree (write update)).mp (Seq.pair f h)).intro.proof

private def staged := conj Growth.written parameters

private def access (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule (conj observation staged) writtenAt := by
  let H := conj observation staged
  have h : Seq [H] H := Seq.top
  have z := (Seq.mp.liftTree relabel).mp (Seq.pair h.first h.second.second.first)
  have d : Seq [H] writtenAt := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx h.second.first.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    have j : Seq [writeStep,seen 131,H] joint :=
      Seq.pair Seq.top.weak (Seq.pair Seq.top h.second.second.weak.weak)
    exact (Seq.mp.liftTree (carry factor update)).mp j
  exact d.intro.proof

private def point (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule (conj CellRead.detail staged) writtenAt := by
  apply Edge.bind 96 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 126 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 95 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 110 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 129 (by decide +kernel) (by decide +kernel)
  exact access factor update

private def frame (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule (conj exposed staged) writtenAt := by
  apply Edge.bind 90 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 91 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 92 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 93 (by decide +kernel) (by decide +kernel)
  apply Edge.bind 94 (by decide +kernel) (by decide +kernel)
  exact point factor update

private def facts := Comparison.facts 122 160 161
private def readOld (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule (conj facts staged) writtenAt := by
  let H := conj facts staged
  have h : Seq [H] H := Seq.top
  have r := (Seq.mp.liftTree CellRead.derive).mp (Seq.pair h.first h.second.second.first.first)
  exact ((Seq.mp.liftTree (frame factor update)).mp (Seq.pair r h.second)).intro.proof

private def input := conj (mem 128 4) (conj address Growth.progress)

private def outerPower : Rule Radix.old (pow 134 4 136) := by
  have h : Seq [Radix.old] Radix.old := Seq.top
  have x : Seq [Radix.old] (pow 134 4 136) :=
    Inst.substitute h.first h.second.second.first (by decide +kernel) (by decide +kernel)
  exact x.intro.proof

private def prepare : Rule input staged := by
  have h : Seq [input] input := Seq.top
  have p := h.second.second
  have a := p.first.first
  have n : Seq [input] (nat 70) := a.first.first.first.first.first.second.first.first
  have r := p.first.second.second.second
  have z := (Seq.mp.liftTree outerPower).mp r
  have t : Seq [input] side := Seq.pair a.second (Seq.pair r.second.first h.second.first)
  have b : Seq [input] (N 137) := p.second.second.first.first
  exact (Seq.pair p.second.second.second
    (Seq.pair t (Seq.pair n (Seq.pair b (Seq.pair h.first z))))).intro.proof

private def allDigits (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule input Append.oldPoint := by
  let Γ := [facts,mem 122 70,input]
  have h : Seq Γ input := Seq.top.weak.weak
  have r := (Seq.mp.liftTree prepare).mp h
  have t := (Seq.mp.liftTree (readOld factor update)).mp
    (Seq.pair (Seq.top : Seq Γ facts) r)
  have q := Seq.gen 161 t.intro (fresh (by decide +kernel))
  have v := Seq.gen 160 q (fresh (by decide +kernel))
  exact (Seq.gen 122 v.intro (fresh (by decide +kernel))).intro.proof

def derive (factor : Rule laws (imp before factored)) (update : Rule source writtenAt) :
    Rule Growth.progress Append.earlier := by
  let Γ := [mem 128 4,address,rowCol,Growth.progress]
  have h : Seq Γ Growth.progress := Seq.top.weak.weak.weak
  have p : Seq Γ input := Seq.pair Seq.top (Seq.pair Seq.top.weak h)
  have d := (Seq.mp.liftTree (allDigits factor update)).mp p
  have v := Seq.gen 128 d.intro.intro (fresh (by decide +kernel))
  have r := Seq.gen 121 v.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 r (fresh (by decide +kernel))).intro.proof

#print axioms derive

end LTF.UD1.Earlier
