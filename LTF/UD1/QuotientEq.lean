import LTF.UD1.AddAssoc
import LTF.UD1.MulPath

/-! D08. If the weight added to the code is P*(B*t), increase
the earlier quotient q to q+t. Keep the original remainder, digit,
radix, and power P throughout the four arithmetic graphs. -/
set_option maxRecDepth 8192

namespace LTF.UD1.Quotient
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Radix (add mul)
open Iteration (N fresh give)
open GraphStep (castSeq)

def old := conj (mul 134 110 95) (conj (add 122 95 126)
  (conj (mul 131 126 96) (add 129 96 2)))
def increase := conj (mul 134 149 150) (conj (mul 131 150 138) (add 2 138 137))
def input := conj addLaw (conj old increase)
def equation := conj (mul 134 125 132) (conj (add 122 132 133)
  (conj (mul 131 133 154) (add 129 154 137)))
def updated := conj (N 125) equation
def result := ex 125 (ex 132 (ex 133 (ex 154 updated)))

private def sum (a b c : Fin 160) := conj (N c) (add a b c)

private def quotient : Rule addLaw (imp (conj (nat 110) (nat 149)) (ex 125 (sum 110 149 125))) := by
  let Γ := [conj (nat 110) (nat 149),addLaw]
  have h : Seq Γ addLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h
  let w := conj (nat 142) (add 110 149 142)
  have t : Seq Γ (imp (conj (nat 110) (nat 149)) (ex 142 w)) :=
    castSeq ((g.inst 110 (by decide +kernel)).inst 149 (by decide +kernel)) (by decide +kernel)
  have d : Seq Γ (ex 125 (sum 110 149 125)) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have p : Seq (w::Γ) w := Seq.top
    have n : Seq (w::Γ) (N 142) := Alpha.convert p.first (by decide +kernel)
    exact give 142 (Seq.pair n p.second) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

private def multiple : Rule addLaw (imp (conj (nat 95) (nat 150)) (ex 132 (sum 95 150 132))) := by
  let Γ := [conj (nat 95) (nat 150),addLaw]
  have h : Seq Γ addLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h
  let w := conj (nat 142) (add 95 150 142)
  have t : Seq Γ (imp (conj (nat 95) (nat 150)) (ex 142 w)) :=
    castSeq ((g.inst 95 (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  have d : Seq Γ (ex 132 (sum 95 150 132)) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have p : Seq (w::Γ) w := Seq.top
    have n : Seq (w::Γ) (N 142) := Alpha.convert p.first (by decide +kernel)
    exact give 142 (Seq.pair n p.second) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

private def shifted : Rule addLaw (imp (conj (nat 126) (nat 150)) (ex 133 (sum 126 150 133))) := by
  let Γ := [conj (nat 126) (nat 150),addLaw]
  have h : Seq Γ addLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h
  let w := conj (nat 142) (add 126 150 142)
  have t : Seq Γ (imp (conj (nat 126) (nat 150)) (ex 142 w)) :=
    castSeq ((g.inst 126 (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  have d : Seq Γ (ex 133 (sum 126 150 133)) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have p : Seq (w::Γ) w := Seq.top
    have n : Seq (w::Γ) (N 142) := Alpha.convert p.first (by decide +kernel)
    exact give 142 (Seq.pair n p.second) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

private def weight : Rule addLaw (imp (conj (nat 96) (nat 138)) (ex 154 (sum 96 138 154))) := by
  let Γ := [conj (nat 96) (nat 138),addLaw]
  have h : Seq Γ addLaw := Seq.top.weak
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h
  let w := conj (nat 142) (add 96 138 142)
  have t : Seq Γ (imp (conj (nat 96) (nat 138)) (ex 142 w)) :=
    castSeq ((g.inst 96 (by decide +kernel)).inst 138 (by decide +kernel)) (by decide +kernel)
  have d : Seq Γ (ex 154 (sum 96 138 154)) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have p : Seq (w::Γ) w := Seq.top
    have n : Seq (w::Γ) (N 142) := Alpha.convert p.first (by decide +kernel)
    exact give 142 (Seq.pair n p.second) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.proof

private def inner (dist : Tree MulAssoc.expansion) :
    Rule (conj (mul 134 110 95) (conj (mul 134 149 150)
      (conj (add 110 149 125) (add 95 150 132)))) (mul 134 125 132) := by
  have h : Seq [] MulAssoc.expansion := ⟨dist⟩
  have p : Seq [] (all 143 (all 144 (all 145 (all 146
      (imp (conj (mul 134 110 143) (conj (mul 134 149 144)
        (conj (add 110 149 145) (add 143 144 146)))) (mul 134 145 146)))))) :=
    castSeq (((h.inst 134 (by decide +kernel)).inst 110 (by decide +kernel)).inst 149 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (imp (conj (mul 134 110 95) (conj (mul 134 149 150)
      (conj (add 110 149 125) (add 95 150 132)))) (mul 134 125 132)) :=
    castSeq ((((p.inst 95 (by decide +kernel)).inst 150 (by decide +kernel)).inst 125
      (by decide +kernel)).inst 132 (by decide +kernel)) (by decide +kernel)
  exact d.proof

private def outer (dist : Tree MulAssoc.expansion) :
    Rule (conj (mul 131 126 96) (conj (mul 131 150 138)
      (conj (add 126 150 133) (add 96 138 154)))) (mul 131 133 154) := by
  have h : Seq [] MulAssoc.expansion := ⟨dist⟩
  have p : Seq [] (all 143 (all 144 (all 145 (all 146
      (imp (conj (mul 131 126 143) (conj (mul 131 150 144)
        (conj (add 126 150 145) (add 143 144 146)))) (mul 131 145 146)))))) :=
    castSeq (((h.inst 131 (by decide +kernel)).inst 126 (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (imp (conj (mul 131 126 96) (conj (mul 131 150 138)
      (conj (add 126 150 133) (add 96 138 154)))) (mul 131 133 154)) :=
    castSeq ((((p.inst 96 (by decide +kernel)).inst 138 (by decide +kernel)).inst 133
      (by decide +kernel)).inst 154 (by decide +kernel)) (by decide +kernel)
  exact d.proof

private def addDigit : Rule addLaw
    (imp (conj (add 122 95 126) (conj (add 95 150 132) (add 126 150 133))) (add 122 132 133)) := by
  have h := (Seq.mp.liftTree AddAssoc.expand).mp (Seq.top : Seq [addLaw] addLaw)
  have p : Seq [addLaw] (all 143 (all 144 (all 145
      (imp (conj (add 122 95 143) (conj (add 95 150 144)
        (add 143 150 145))) (add 122 144 145))))) :=
    castSeq (((h.inst 122 (by decide +kernel)).inst 95 (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  have d : Seq [addLaw] (imp (conj (add 122 95 126) (conj (add 95 150 132)
      (add 126 150 133))) (add 122 132 133)) :=
    castSeq (((p.inst 126 (by decide +kernel)).inst 132 (by decide +kernel)).inst 133 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

private def addRemainder : Rule addLaw
    (imp (conj (add 129 96 2) (conj (add 96 138 154) (add 2 138 137))) (add 129 154 137)) := by
  have h := (Seq.mp.liftTree AddAssoc.expand).mp (Seq.top : Seq [addLaw] addLaw)
  have p : Seq [addLaw] (all 143 (all 144 (all 145
      (imp (conj (add 129 96 143) (conj (add 96 138 144)
        (add 143 138 145))) (add 129 144 145))))) :=
    castSeq (((h.inst 129 (by decide +kernel)).inst 96 (by decide +kernel)).inst 138 (by decide +kernel)) (by decide +kernel)
  have d : Seq [addLaw] (imp (conj (add 129 96 2) (conj (add 96 138 154)
      (add 2 138 137))) (add 129 154 137)) :=
    castSeq (((p.inst 2 (by decide +kernel)).inst 154 (by decide +kernel)).inst 137 (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

private def ctx := [sum 96 138 154,sum 126 150 133,sum 95 150 132,sum 110 149 125,input]

private def chain (dist : Tree MulAssoc.expansion) : Seq ctx result := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have o := h.second.first
  have i := h.second.second
  have q : Seq ctx (sum 110 149 125) := Seq.top.weak.weak.weak
  have a : Seq ctx (sum 95 150 132) := Seq.top.weak.weak
  have b : Seq ctx (sum 126 150 133) := Seq.top.weak
  have c : Seq ctx (sum 96 138 154) := Seq.top
  have m := (Seq.mp.liftTree (inner dist)).mp
    (Seq.pair o.first (Seq.pair i.first (Seq.pair q.second a.second)))
  have s := ((Seq.mp.liftTree addDigit).mp h.first).mp
    (Seq.pair o.second.first (Seq.pair a.second b.second))
  have n := (Seq.mp.liftTree (outer dist)).mp
    (Seq.pair o.second.second.first (Seq.pair i.second.first (Seq.pair b.second c.second)))
  have t := ((Seq.mp.liftTree addRemainder).mp h.first).mp
    (Seq.pair o.second.second.second (Seq.pair c.second i.second.second))
  have w : Seq ctx updated := Seq.pair q.first (Seq.pair m (Seq.pair s (Seq.pair n t)))
  exact Seq.witness 125 (Seq.witness 132 (Seq.witness 133 (Seq.witness 154 w)))

def revise (dist : Tree MulAssoc.expansion) : Rule input result := by
  have h : Seq [input] input := Seq.top
  have o := h.second.first
  have i := h.second.second
  have q := ((Seq.mp.liftTree quotient).mp h.first).mp
    (Seq.pair o.first.second.first i.first.second.first)
  have a := ((Seq.mp.liftTree multiple).mp h.first).mp
    (Seq.pair o.second.first.second.first i.second.first.second.first)
  have b := ((Seq.mp.liftTree shifted).mp h.first).mp
    (Seq.pair o.second.second.first.second.first i.second.first.second.first)
  have c := ((Seq.mp.liftTree weight).mp h.first).mp
    (Seq.pair o.second.second.second.second.first i.second.second.second.first)
  have d : Seq [input] result := by
    apply Seq.obtainEx q _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx c.weak.weak.weak (chain dist) (fresh (by decide +kernel)) (by decide +kernel)
  exact d.intro.proof

#print axioms revise
end LTF.UD1.Quotient
