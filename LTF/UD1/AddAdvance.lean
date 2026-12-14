import LTF.UD1.AddOutput

/-! Recover the successor relation from two successful addition graphs
at consecutive inputs. A newly extended history is compared with the
supplied second graph at its actual endpoint. -/
set_option maxRecDepth 8192

namespace LTF.UD1.AddAdvance
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (add)
open GraphStep (castSeq)

private def args := conj (add 140 141 142) (conj (succAt 141 143) (add 140 143 144))
private def made := conj (N 145) (succAt 142 145)

private def make : Rule (N 142) (ex 145 made) := by
  have h : Seq [N 142] (N 142) := Seq.top
  have t : Seq [N 142] (imp (N 142) (ex 5 (succAt 142 5))) :=
    (Seq.mp.liftTree Iteration.supply).inst 142 (by decide +kernel)
  have z : Seq [N 142] (ex 145 (succAt 142 145)) := Alpha.convert (t.mp h) (by decide +kernel)
  have n : Seq [N 142] (imp (N 142) (all 5 (imp (succAt 142 5) (N 5)))) :=
    (Seq.mp.liftTree Iteration.succNat).inst 142 (by decide +kernel)
  have m : Seq [N 142] (imp (succAt 142 145) (N 145)) := (n.mp h).inst 145 (by decide +kernel)
  have d : Seq [N 142] (ex 145 made) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 145 (Seq.pair (m.weak.mp Seq.top) Seq.top)
  exact d.intro.proof

private def advance : Rule (conj (succAt 141 143) (conj (add 140 141 142) made))
    (add 140 143 145) := by
  have g := Tree.generalize 142 (Tree.generalize 139 (Tree.generalize 4
    (Tree.generalize 5 GraphStep.addStep)))
  have h : Seq [] (imp (conj (succAt 141 143) (conj (add 140 141 142) made))
      (add 140 143 145)) :=
    castSeq (((((Seq.mp.liftTree g).inst 145 (by decide +kernel)).inst 142
      (by decide +kernel)).inst 141 (by decide +kernel)).inst 143 (by decide +kernel)) (by decide +kernel)
  exact h.proof

private def compare : Rule AddOutput.outputs (imp args (succAt 142 144)) := by
  let Γ := [args,AddOutput.outputs]
  have h : Seq Γ AddOutput.outputs := Seq.top.weak
  have p : Seq Γ args := Seq.top
  have a : Seq Γ (AddOutput.check 140 141 142 142) :=
    castSeq ((((h.inst 140 (by decide +kernel)).inst 141 (by decide +kernel)).inst 142
      (by decide +kernel)).inst 142 (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (AddOutput.check 140 143 145 144) :=
    castSeq ((((h.inst 140 (by decide +kernel)).inst 143 (by decide +kernel)).inst 145
      (by decide +kernel)).inst 144 (by decide +kernel)) (by decide +kernel)
  have z := (Seq.mp.liftTree make).mp (a.mp p.first).first
  have d : Seq Γ (succAt 142 144) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    have u : Seq (made::Γ) made := Seq.top
    have v := (Seq.mp.liftTree advance).mp
      (Seq.pair p.second.first.weak (Seq.pair p.first.weak u))
    have e := (b.weak.mp v).second.mp p.second.second.weak
    exact eqMove e u.second (by decide +kernel)
  exact d.intro.intro.proof

def step : Rule addLaw (all 140 (all 141 (all 142 (all 143 (all 144
    (imp args (succAt 142 144))))))) := by
  have d : Seq [addLaw] (imp args (succAt 142 144)) := ⟨cut AddOutput.derive compare⟩
  have a := Seq.gen 144 d (fresh (by decide +kernel))
  have b := Seq.gen 143 a (fresh (by decide +kernel))
  have c := Seq.gen 142 b (fresh (by decide +kernel))
  exact (Seq.gen 140 (Seq.gen 141 c (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

#print axioms step
end LTF.UD1.AddAdvance
