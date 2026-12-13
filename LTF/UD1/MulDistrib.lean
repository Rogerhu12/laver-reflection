import LTF.UD1.MulBridge

/-! Prove x*(y+n) = x*y + x*n by internal induction on n. No new
arithmetic graphs are introduced. At the successor index the supplied
three traces are compared with actual predecessor traces. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulDistrib
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Iteration (N fresh give)
open Radix (add mul)
open GraphStep (castSeq)

private def base : Rule start (Induction.base (result 0)) := by
  let Γ := [args 4 133 134 135,vacuous 4,start]
  have h : Seq Γ start := Seq.top.weak.weak
  have t : Seq Γ (args 4 133 134 135) := Seq.top
  have z : Seq Γ (vacuous 4) := Seq.top.weak
  have m := Tree.generalize 134 (Tree.generalize 125 Radix.timesEmpty)
  have a := Tree.generalize 122 (Tree.generalize 125 Radix.plusEmpty)
  have p : Seq Γ (imp (conj (N 130) (vacuous 4)) (mul 130 4 4)) :=
    castSeq (((Seq.mp.liftTree m).inst 130 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have q : Seq Γ (imp (conj (N 131) (vacuous 4)) (add 131 4 131)) :=
    castSeq (((Seq.mp.liftTree a).inst 131 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have r : Seq Γ (imp (conj (N 132) (vacuous 4)) (add 132 4 132)) :=
    castSeq (((Seq.mp.liftTree a).inst 132 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have eu := ((Seq.mp.liftTree check0).mp (q.mp (Seq.pair h.second.first z))).second.mp t.second.first
  have ev := ((Seq.mp.liftTree check1).mp (p.mp (Seq.pair h.first z))).second.mp t.first
  have y : Seq Γ (add 132 134 132) := castSeq (eqMove ev
    (r.mp (Seq.pair h.second.second.first z)) (by decide +kernel)) (by decide +kernel)
  have ew := ((Seq.mp.liftTree check2).mp y).second.mp t.second.second
  have u : Seq Γ (mul 130 133 132) :=
    castSeq (eqMove eu h.second.second.second (by decide +kernel)) (by decide +kernel)
  have w : Seq Γ (mul 130 133 135) :=
    castSeq (eqMove ew u (by decide +kernel)) (by decide +kernel)
  have k := Seq.gen 135 w.intro (fresh (by decide +kernel))
  have v := Seq.gen 133 (Seq.gen 134 k (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have b : Seq [start] (Induction.base (result 0)) :=
    castSeq (Seq.gen 4 v.intro (fresh (by decide +kernel))) (by decide +kernel)
  exact b.intro.proof

private def pick136 : Rule (conj (N 131) (N 4))
    (ex 136 (conj (N 136) (add 131 4 136))) := by
  let H := conj (N 131) (N 4)
  have d := (Address.existence B.ArithGraph.addition).mp LTF.UD1.addition
  have t : Seq [H] (imp H (ex 142 (conj (N 142) (add 131 4 142)))) :=
    castSeq (((Seq.mp.liftTree d).inst 131 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have p : Seq [H] (ex 136 (conj (N 136) (add 131 4 136))) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 Seq.top (by decide +kernel) (by decide +kernel)
  exact p.intro.proof

private def pick137 : Rule (conj (N 130) (N 4))
    (ex 137 (conj (N 137) (mul 130 4 137))) := by
  let H := conj (N 130) (N 4)
  have d := (Address.existence B.ArithGraph.multiplication).mp IterProduct.total
  have t : Seq [H] (imp H (ex 142 (conj (N 142) (mul 130 4 142)))) :=
    castSeq (((Seq.mp.liftTree d).inst 130 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have p : Seq [H] (ex 137 (conj (N 137) (mul 130 4 137))) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 Seq.top (by decide +kernel) (by decide +kernel)
  exact p.intro.proof

private def pick138 : Rule (conj (N 132) (N 137))
    (ex 138 (conj (N 138) (add 132 137 138))) := by
  let H := conj (N 132) (N 137)
  have d := (Address.existence B.ArithGraph.addition).mp LTF.UD1.addition
  have t : Seq [H] (imp H (ex 142 (conj (N 142) (add 132 137 142)))) :=
    castSeq (((Seq.mp.liftTree d).inst 132 (by decide +kernel)).inst 137 (by decide +kernel)) (by decide +kernel)
  have p : Seq [H] (ex 138 (conj (N 138) (add 132 137 138))) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 142 Seq.top (by decide +kernel) (by decide +kernel)
  exact p.intro.proof

private def ctx := [args 5 133 134 135,succAt 4 5,result 4,N 4,start]
private def left := conj (N 136) (add 131 4 136)
private def middle := conj (N 137) (mul 130 4 137)
private def right := conj (N 138) (add 132 137 138)

private def applyPrevious : Rule (result 4)
    (imp (args 4 136 137 138) (mul 130 136 138)) := by
  have h : Seq [result 4] (result 4) := Seq.top
  have t : Seq [result 4] (imp (args 4 136 137 138) (mul 130 136 138)) :=
    castSeq ((((h).inst 136 (by decide +kernel)).inst 137 (by decide +kernel)).inst 138 (by decide +kernel)) (by decide +kernel)
  exact t.intro.proof

private def successor : Seq ctx (mul 130 133 135) := by
  have h : Seq ctx start := Seq.top.weak.weak.weak.weak
  have n : Seq ctx (N 4) := Seq.top.weak.weak.weak
  have p : Seq ctx (result 4) := Seq.top.weak.weak
  have s : Seq ctx (succAt 4 5) := Seq.top.weak
  have w : Seq ctx (args 5 133 134 135) := Seq.top
  have a := (Seq.mp.liftTree pick136).mp (Seq.pair h.second.first n)
  have b := (Seq.mp.liftTree pick137).mp (Seq.pair h.first n)
  apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
  have m : Seq (middle::left::ctx) middle := Seq.top
  have c := (Seq.mp.liftTree pick138).mp (Seq.pair h.second.second.first.weak.weak m.first)
  apply Seq.obtainEx c _ (fresh (by decide +kernel)) (by decide +kernel)
  let Δ := right::middle::left::ctx
  have x : Seq Δ left := Seq.top.weak.weak
  have y : Seq Δ right := Seq.top
  have old : Seq Δ (args 4 136 137 138) := Seq.pair m.second.weak (Seq.pair x.second y.second)
  have u := ((Seq.mp.liftTree applyPrevious).mp p.weak.weak.weak).mp old
  exact ((Seq.mp.liftTree nextPoint).mp (Seq.pair s.weak.weak.weak
    (Seq.pair old w.weak.weak.weak))).mp u

private def iterate : Rule start (Induction.result (result 0)) := by
  have a := Seq.gen 135 successor.intro (fresh (by decide +kernel))
  have b := Seq.gen 133 (Seq.gen 134 a (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have c := Seq.gen 5 b.intro (fresh (by decide +kernel))
  have s : Seq [start] (Induction.onNaturals (result 0)) :=
    castSeq (Seq.gen 4 c.intro.intro (fresh (by decide +kernel))) (by decide +kernel)
  have i := Induction.guardedProof (result 0)
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree i).mp (show Seq [start] (Induction.base (result 0))
    from ⟨base⟩)).mp s).intro.proof

def law (x y n z v u w : Fin 160) := imp (conj (mul x y z)
  (conj (mul x n v) (conj (add y n u) (add z v w)))) (mul x u w)

private def inlineLaw : Tree (law 130 131 129 132 134 133 135) := by
  let H := conj (mul 130 131 132) (args 129 133 134 135)
  have h : Seq [H] H := Seq.top
  have v := ((Seq.mp.liftTree check4).mp h.first).first
  have p : Seq [H] start := Seq.pair h.first.first
    (Seq.pair h.first.second.first (Seq.pair v h.first))
  have j := (Seq.mp.liftTree iterate).mp p
  have t : Seq [H] (imp (N 129) (result 129)) :=
    castSeq (j.inst 129 (by decide +kernel)) (by decide +kernel)
  exact ((t.mp h.second.first.second.first).spec.spec.spec.mp h.second).intro.proof

private def rebind {p q : Formula} (i j : Nat) (d : Tree p)
    (ok : p.allowed i j = true) (e : p.change i j = q) : Tree q := by
  have h : Seq [] q := castSeq ((Seq.mp.liftTree (Tree.generalize i d)).inst j ok) e
  exact h.proof

private def bind0 : Tree (law 140 131 129 132 134 133 135) :=
  rebind 130 140 inlineLaw (by decide +kernel) (by decide +kernel)
private def bind1 : Tree (law 140 141 129 132 134 133 135) :=
  rebind 131 141 bind0 (by decide +kernel) (by decide +kernel)
private def bind2 : Tree (law 140 141 142 132 134 133 135) :=
  rebind 129 142 bind1 (by decide +kernel) (by decide +kernel)
private def bind3 : Tree (law 140 141 142 143 134 133 135) :=
  rebind 132 143 bind2 (by decide +kernel) (by decide +kernel)
private def bind4 : Tree (law 140 141 142 143 144 133 135) :=
  rebind 134 144 bind3 (by decide +kernel) (by decide +kernel)
private def bind5 : Tree (law 140 141 142 143 144 145 135) :=
  rebind 133 145 bind4 (by decide +kernel) (by decide +kernel)
private def bind6 : Tree (law 140 141 142 143 144 145 146) :=
  rebind 135 146 bind5 (by decide +kernel) (by decide +kernel)

def expand : Tree (all 140 (all 141 (all 142 (all 143 (all 144 (all 145
    (all 146 (law 140 141 142 143 144 145 146)))))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142
    (Tree.generalize 143 (Tree.generalize 144 (Tree.generalize 145
      (Tree.generalize 146 bind6))))))

#print axioms expand
end LTF.UD1.MulDistrib
