import LTF.UD1.IterProduct
import LTF.UD1.Address

/-! Recover the additive step from two successful multiplication graphs
at consecutive inputs. A newly extended history is compared with the
supplied second graph at its actual endpoint. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulAdvance
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (mul add)
open GraphStep (castSeq)

private def args := conj (mul 140 141 142) (conj (succAt 141 143) (mul 140 143 144))
private def made := conj (N 145) (add 142 140 145)

private def make : Rule (conj (N 142) (N 140)) (ex 145 made) := by
  let H := conj (N 142) (N 140)
  have h : Seq [H] H := Seq.top
  have t := (Address.existence B.ArithGraph.addition).mp LTF.UD1.addition
  let W := ex 145 (conj (N 145) (add 140 141 145))
  have g : Seq [] (all 140 (all 141 (imp (conj (N 140) (N 141)) W))) := by
    have d : Seq [] (imp (conj (N 140) (N 141)) (ex 142 (conj (N 142) (add 140 141 142)))) :=
      (Seq.mp.liftTree t).spec.spec
    let R := conj (N 140) (N 141)
    have m : Seq [R] W := by
      apply Seq.obtainEx (d.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
      exact Iteration.give 142 Seq.top (by decide +kernel) (by decide +kernel)
    exact Seq.gen 140 (Seq.gen 141 m.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have p : Seq [H] (imp H (ex 145 made)) :=
    castSeq (((Seq.mp.liftTree g.proof).inst 142 (by decide +kernel)).inst 140
      (by decide +kernel)) (by decide +kernel)
  exact (p.mp h).intro.proof

private def advance : Rule (conj (succAt 141 143) (conj (mul 140 141 142) made))
    (mul 140 143 145) := by
  have g := Tree.generalize 142 (Tree.generalize 139 (Tree.generalize 4
    (Tree.generalize 5 GraphStep.mulStep)))
  have h : Seq [] (imp (conj (succAt 141 143) (conj (mul 140 141 142) made))
      (mul 140 143 145)) :=
    castSeq (((((Seq.mp.liftTree g).inst 145 (by decide +kernel)).inst 142
      (by decide +kernel)).inst 141 (by decide +kernel)).inst 143 (by decide +kernel)) (by decide +kernel)
  exact h.proof

private def compare : Rule IterProduct.outputs (imp args (add 142 140 144)) := by
  let Γ := [args,IterProduct.outputs]
  have h : Seq Γ IterProduct.outputs := Seq.top.weak
  have p : Seq Γ args := Seq.top
  have a : Seq Γ (IterProduct.check 140 141 142 142) :=
    castSeq ((((h.inst 140 (by decide +kernel)).inst 141 (by decide +kernel)).inst 142
      (by decide +kernel)).inst 142 (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (IterProduct.check 140 143 145 144) :=
    castSeq ((((h.inst 140 (by decide +kernel)).inst 143 (by decide +kernel)).inst 145
      (by decide +kernel)).inst 144 (by decide +kernel)) (by decide +kernel)
  have z := (Seq.mp.liftTree make).mp (Seq.pair (a.mp p.first).first p.first.first)
  have d : Seq Γ (add 142 140 144) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    have u : Seq (made::Γ) made := Seq.top
    have v := (Seq.mp.liftTree advance).mp
      (Seq.pair p.second.first.weak (Seq.pair p.first.weak u))
    have e := (b.weak.mp v).second.mp p.second.second.weak
    exact castSeq (eqMove e u.second (by decide +kernel)) (by decide +kernel)
  exact d.intro.intro.proof

def conditional : Rule mulLaw (all 140 (all 141 (all 142 (all 143 (all 144
    (imp args (add 142 140 144))))))) := by
  have d : Seq [mulLaw] (imp args (add 142 140 144)) := ⟨cut IterProduct.derive compare⟩
  have a := Seq.gen 144 d (fresh (by decide +kernel))
  have b := Seq.gen 143 a (fresh (by decide +kernel))
  have c := Seq.gen 142 b (fresh (by decide +kernel))
  exact (Seq.gen 140 (Seq.gen 141 c (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def step : Tree (all 140 (all 141 (all 142 (all 143 (all 144
    (imp args (add 142 140 144))))))) := conditional.mp IterProduct.total

#print axioms step
end LTF.UD1.MulAdvance
