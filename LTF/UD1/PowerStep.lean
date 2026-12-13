import LTF.UD1.IterProgress

/-! D08. Extend the very same history for the scale of a prefix.
At the successor index the next entry is obtained by multiplication on
the right by the radix. The last entry of the old history is natural by
its pairs-only clause and injectivity of the ordered pair. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Radix
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh record cell clean coordinates K item advance)

def pow (a b c : Fin 160) := OpenB.read (B.ArithGraph.exponentiation a b c)
def mul (a b c : Fin 160) := OpenB.read (B.ArithGraph.multiplication a b c)
def add (a b c : Fin 160) := OpenB.read (B.ArithGraph.addition a b c)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

private def history := record .pow 130 4 139
private def oldGraph := conj (N 140) (conj (N 4) (ex 130 history))
private def normalize : Rule (pow 140 4 139) oldGraph :=
  Alpha.sound 200 _ _ (by decide +kernel)

private def endpoint := conj (mem 113 130) (K 113 4 139)
private def range : Rule history (N 139) := by
  have h : Seq [history] history := Seq.top
  have t : Seq [history] (imp (mem 113 130) (ex 162 (ex 163 (item 113 4 162 163)))) :=
    h.first.inst 113 (by decide +kernel)
  have z : Seq [history] (imp (K 113 162 163) (imp (K 113 4 139)
      (conj (eq 162 4) (eq 163 139)))) :=
    (((((Seq.mp.liftTree coordinates).inst 113 (by decide +kernel)).inst 162
      (by decide +kernel)).inst 163 (by decide +kernel)).inst 4 (by decide +kernel)).inst 139 (by decide +kernel)
  have e : Seq [history] (ex 113 endpoint) :=
    Alpha.convert h.second.second.second.second (by decide +kernel)
  have d : Seq [history] (N 139) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    have m : Seq [endpoint,history] endpoint := Seq.top
    apply Seq.obtainEx (t.weak.mp m.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [item 113 4 162 163,ex 163 (item 113 4 162 163),endpoint,history]
    have a : Seq Γ (item 113 4 162 163) := Seq.top
    have v := (z.weak.weak.weak.mp a.second.second).mp m.second.weak.weak
    exact exactAt (eqMove v.second a.second.first (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

def naturalValue : Rule (pow 140 4 139) (N 139) := by
  have h : Seq [oldGraph] oldGraph := Seq.top
  have d := (Seq.mp.liftTree (forgetOne 130 (by decide +kernel) range)).mp h.second.second
  exact cut normalize d.intro.proof

private def input := conj (succAt 4 5) (conj oldGraph
  (conj (N 142) (advance .pow 139 142)))

private def extend : Rule input (Iteration.graph .pow 5 142) := by
  have h : Seq [input] input := Seq.top
  have s := h.second.first.second
  have a : Seq [input] (ex 160 (Iteration.extension 5)) :=
    (Seq.mp.liftTree Iteration.appendOne).inst 5 (by decide +kernel)
  have e : Seq [input] (ex 160 (record .pow 160 5 142)) := by
    apply Seq.obtainEx s.second _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [Iteration.extension 5,history,input]
    have p : Seq Γ history := Seq.top.weak
    have r : Seq Γ input := Seq.top.weak.weak
    have v : Seq Γ Iteration.pre := Seq.pair Seq.top (Seq.pair r.first
      (Seq.pair (Seq.pair p.first p.second.first) r.second.second.first))
    have t : Seq Γ (Iteration.ready .pow) :=
      Seq.pair v (Seq.pair p (Seq.pair s.first.weak.weak r.second.second.second))
    exact Seq.witness 160 ((Seq.mp.liftTree (Iteration.continueRecord .pow)).mp t)
  have n := ((Seq.mp.liftTree Iteration.succNat).spec.mp s.first).spec.mp h.first
  exact (Seq.pair h.second.first.first (Seq.pair n e)).intro.proof

private def advanceMul : Rule (mul 139 140 142) (advance .pow 139 142) :=
  Alpha.sound 200 _ _ (by decide +kernel)

private def output : Rule (Iteration.graph .pow 5 142) (pow 140 5 142) :=
  Alpha.sound 200 _ _ (by decide +kernel)

def step (b z t : Fin 160) := conj (succAt 4 5)
  (conj (pow b 4 z) (conj (nat t) (mul z b t)))

def powerStep : Rule (step 140 139 142) (pow 140 5 142) := by
  have h : Seq [step 140 139 142] (step 140 139 142) := Seq.top
  have w := (Seq.mp.liftTree normalize).mp h.second.first
  have v := (Seq.mp.liftTree advanceMul).mp h.second.second.second
  have n : Seq [step 140 139 142] (N 142) := Alpha.convert h.second.second.first (by decide +kernel)
  have a := (Seq.mp.liftTree extend).mp (Seq.pair h.first (Seq.pair w (Seq.pair n v)))
  exact ((Seq.mp.liftTree output).mp a).intro.proof

#print axioms naturalValue
#print axioms powerStep

end LTF.UD1.Radix
