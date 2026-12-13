import LTF.UD1.LastCell

/-! D08. One selected digit determines a single extension of the old
code. All tests at the new address use that digit, including positions
at which the product has more than one syntactic witness. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Growth
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open PackingPrefix (address cellsAt sizedAt)
open Radix (old mul add)

private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d


def agrees := cellsAt (imp (eq 128 4) (all 122 (imp (mem 122 70)
  (imp Digits.product (eq 123 122)))))
def picked := conj (mem 123 70) agrees
def written := ex 138 (conj (mul 136 123 138) (add 2 138 137))
def next := conj ((sizedAt 5).change 2 137) written
def core := conj arithmetic (conj (succAt 4 5) (conj (N 2) old))
def progress := conj core (conj picked next)

private def localData := conj addLaw (conj (nat 70)
  (conj (N 2) (conj (N 137) (conj old (conj agrees written)))))

private def atCell : Rule localData Append.current := by
  let Γ := [Digits.product,mem 122 70,eq 128 4,address,rowCol,localData]
  have h : Seq Γ localData := Seq.top.weak.weak.weak.weak.weak
  have x : Seq Γ (mem 122 70) := Seq.top.weak
  have e : Seq Γ (eq 128 4) := Seq.top.weak.weak
  have a : Seq Γ address := Seq.top.weak.weak.weak
  have b : Seq Γ rowCol := Seq.top.weak.weak.weak.weak
  have w := h.second.second.second.second
  have p := ((w.second.first.spec.spec.mp b).spec.mp a).mp e
  have y := (p.spec.mp x).mp (Seq.top : Seq Γ Digits.product)
  have t : Seq Γ Radix.equation := exactAt (eqMove y w.second.second (by decide +kernel)) (by decide +kernel)
  have u : Seq Γ Radix.lastInput := Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first (Seq.pair h.second.second.second.first
      (Seq.pair w.first (Seq.pair x t)))))
  have d := (((Seq.mp.liftTree Radix.last).mp u).mp a).mp e
  have q := Seq.gen 122 d.intro.intro (fresh (by decide +kernel))
  have r := Seq.gen 128 q.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 120 (Seq.gen 121 r.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def current : Rule progress Append.current := by
  have h : Seq [progress] progress := Seq.top
  have s := h.first.first
  have n : Seq [progress] (nat 70) := s.first.first.first.first.first.second.first.first
  have p : Seq [progress] (N 137) := h.second.second.first.first
  have a : Seq [progress] localData := Seq.pair s.second.first (Seq.pair n
    (Seq.pair h.first.second.second.first (Seq.pair p (Seq.pair h.first.second.second.second
      (Seq.pair h.second.first.second h.second.second.second)))))
  exact ((Seq.mp.liftTree atCell).mp a).intro.proof

private def args := conj addLaw (conj mulLaw (conj (succAt 4 5)
  (conj (N 2) (conj old (conj (N 123) (mem 123 134))))))
private def write : Rule args (ex 137 next) := by
  have h : Seq [] (imp args (ex 137 next)) :=
    exactAt ((Seq.mp.liftTree (Tree.generalize 122 Radix.write)).inst 123 (by decide +kernel)) (by decide +kernel)
  exact h.proof

private def digitBounds : Rule (conj (nat 70) (conj (succAt 70 134) (mem 123 70)))
    (conj (N 123) (mem 123 134)) := by
  let H := conj (nat 70) (conj (succAt 70 134) (mem 123 70))
  have h : Seq [H] H := Seq.top
  have m : Seq [H] (imp (N 70) (down 70)) := (Seq.mp.liftTree membersNatural).inst 70 (by decide +kernel)
  have k : Seq [H] (imp (mem 123 70) (N 123)) :=
    (m.mp (Alpha.convert h.first (by decide +kernel))).inst 123 (by decide +kernel)
  have s : Seq [H] (iff (mem 123 134) (le 123 70)) := h.second.first.inst 123 (by decide +kernel)
  have b := s.second.mp (Seq.intro (Seq.boom h.second.second.weak Seq.top))
  exact (Seq.pair (k.mp h.second.second) b).intro.proof

private def grow : Rule (conj core picked) (ex 137 next) := by
  let H := conj core picked
  have h : Seq [H] H := Seq.top
  have a := h.first.first
  have t := h.first.second
  have o := t.second.second
  have n : Seq [H] (nat 70) := a.first.first.first.first.first.second.first.first
  have b := (Seq.mp.liftTree digitBounds).mp
    (Seq.pair n (Seq.pair o.second.first h.second.first))
  have r : Seq [H] args := Seq.pair a.second.first (Seq.pair a.second.second.first
    (Seq.pair t.first (Seq.pair t.second.first (Seq.pair o b))))
  exact ((Seq.mp.liftTree write).mp r).intro.proof

private def complete (earlier : Rule progress Append.earlier) :
    Rule (conj core picked) (ex 137 Append.increment) := by
  let H := conj core picked
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 137 Append.increment) := by
    apply Seq.obtainEx ((Seq.mp.liftTree grow).mp h) _ (fresh (by decide +kernel)) (by decide +kernel)
    have n : Seq [next,H] next := Seq.top
    have a : Seq [next,H] progress := Seq.pair h.first.weak (Seq.pair h.second.weak n)
    have p := (Seq.mp.liftTree earlier).mp a
    have q := (Seq.mp.liftTree current).mp a
    exact Seq.witness 137 (Seq.pair n.first (Seq.pair p q))
  exact d.intro.proof

private def append (choice : Rule arithmetic (ex 123 picked))
    (earlier : Rule progress Append.earlier) : Rule core (ex 137 Append.increment) := by
  have h : Seq [core] core := Seq.top
  have d : Seq [core] (ex 137 Append.increment) := by
    apply Seq.obtainEx ((Seq.mp.liftTree choice).mp h.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree (complete earlier)).mp (Seq.pair h.weak Seq.top)
  exact d.intro.proof

def growth (choice : Rule arithmetic (ex 123 picked))
    (earlier : Rule progress Append.earlier) : Rule arithmetic Append.growth := by
  let Γ := [sizedAt 4,succAt 4 5,N 4,arithmetic]
  have h : Seq Γ arithmetic := Seq.top.weak.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have a : Seq Γ (sizedAt 4) := Seq.top
  have d : Seq Γ (ex 137 Append.increment) := by
    apply Seq.obtainEx a.second _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree (append choice earlier)).mp
      (Seq.pair h.weak.weak.weak (Seq.pair s.weak.weak.weak
        (Seq.pair a.first.weak.weak.weak Seq.top)))
  have p := Seq.gen 2 d.intro (fresh (by decide +kernel))
  have q := Seq.gen 5 p.intro (fresh (by decide +kernel))
  exact (Seq.gen 4 q.intro (fresh (by decide +kernel))).intro.proof

#print axioms current
#print axioms growth

end LTF.UD1.Growth
