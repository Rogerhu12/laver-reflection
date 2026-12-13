import LTF.UD1.ZeroSteps
import LTF.UD1.MulOutput
import LTF.UD1.Address

/-! Simultaneous induction on two products. Distributivity preserves
the graph relating their endpoints and the very same new endpoints
are used in both histories. -/
set_option maxRecDepth 8192

namespace LTF.UD1.MulAssoc
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh give)
open Radix (add mul)
open GraphStep (castSeq)

def expansion := all 140 (all 141 (all 142 (all 143 (all 144 (all 145 (all 146
  (imp (conj (mul 140 141 143) (conj (mul 140 142 144)
    (conj (add 141 142 145) (add 143 144 146)))) (mul 140 145 146))))))))

def start := conj (N 141) (conj (N 143) (mul 140 141 143))
def line (i u v : Fin 160) := conj (N u) (conj (N v)
  (conj (mul 141 i u) (conj (mul 140 u v) (mul 143 i v))))
def path (i : Fin 160) := ex 147 (ex 148 (line i 147 148))

private def base : Rule start (all 4 (imp (vacuous 4) (path 4))) := by
  let Γ := [vacuous 4,start]
  have h : Seq Γ start := Seq.top.weak
  have z : Seq Γ (vacuous 4) := Seq.top
  have n := (Seq.mp.liftTree Iteration.emptyNat).spec.mp z
  have m : Seq Γ (N 140) := Alpha.convert h.second.second.first (by decide +kernel)
  have v := Tree.generalize 134 (Tree.generalize 125 Radix.timesEmpty)
  have a : Seq Γ (imp (conj (N 141) (vacuous 4)) (mul 141 4 4)) :=
    castSeq (((Seq.mp.liftTree v).inst 141 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have b : Seq Γ (imp (conj (N 143) (vacuous 4)) (mul 143 4 4)) :=
    castSeq (((Seq.mp.liftTree v).inst 143 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have c : Seq Γ (imp (conj (N 140) (vacuous 4)) (mul 140 4 4)) :=
    castSeq (((Seq.mp.liftTree v).inst 140 (by decide +kernel)).inst 4 (by decide +kernel)) (by decide +kernel)
  have r : Seq Γ (line 4 4 4) := Seq.pair n (Seq.pair n
    (Seq.pair (a.mp (Seq.pair h.first z)) (Seq.pair (c.mp (Seq.pair m z))
      (b.mp (Seq.pair h.second.first z)))))
  have t : Seq Γ (ex 148 (line 4 4 148)) := give 4 r (by decide +kernel) (by decide +kernel)
  have d : Seq Γ (path 4) := give 4 t (by decide +kernel) (by decide +kernel)
  exact (Seq.gen 4 d.intro (fresh (by decide +kernel))).intro.proof

private def rise (x y z : Fin 160) := conj (N z) (add x y z)

private def choose : Rule addLaw (imp (N 147) (imp (N 141) (ex 149 (rise 147 141 149)))) := by
  let Γ := [N 141,N 147,addLaw]
  have h : Seq Γ addLaw := Seq.top.weak.weak
  have a : Seq Γ (nat 147) := Alpha.convert (Seq.top.weak : Seq Γ (N 147)) (by decide +kernel)
  have b : Seq Γ (nat 141) := Alpha.convert (Seq.top : Seq Γ (N 141)) (by decide +kernel)
  let w := conj (nat 142) (add 147 141 142)
  have g := (Seq.mp.liftTree (Address.existence B.ArithGraph.addition)).mp h
  have t : Seq Γ (imp (conj (nat 147) (nat 141)) (ex 142 w)) :=
    castSeq (g.inst 147 (by decide +kernel)).spec (by decide +kernel)
  have d : Seq Γ (ex 149 (rise 147 141 149)) := by
    apply Seq.obtainEx (t.mp (Seq.pair a b)) _ (fresh (by decide +kernel)) (by decide +kernel)
    have p : Seq (w::Γ) w := Seq.top
    have n : Seq (w::Γ) (N 142) := Alpha.convert p.first (by decide +kernel)
    exact give 142 (Seq.pair n p.second) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.intro.proof

private def second : Rule addLaw (imp (N 148) (imp (N 143) (ex 150 (rise 148 143 150)))) := by
  have h : Seq [addLaw] (imp (N 147) (imp (N 141) (ex 149 (rise 147 141 149)))) := ⟨choose⟩
  have w := Seq.gen 147 (Seq.gen 141 h (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have p : Seq [addLaw] (imp (N 148) (imp (N 143) (ex 149 (rise 148 143 149)))) :=
    castSeq ((w.inst 148 (by decide +kernel)).inst 143 (by decide +kernel)) (by decide +kernel)
  let Γ := [N 143,N 148,addLaw]
  have k : Seq Γ (ex 149 (rise 148 143 149)) := (p.weak.weak.mp Seq.top.weak).mp Seq.top
  have d : Seq Γ (ex 150 (rise 148 143 150)) := by
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    exact give 149 (Seq.top : Seq (rise 148 143 149::Γ) (rise 148 143 149)) (by decide +kernel) (by decide +kernel)
  exact d.intro.intro.intro.proof

private def left : Rule (conj (succAt 4 5) (conj (mul 141 4 147) (rise 147 141 149)))
    (mul 141 5 149) := by
  have g := Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142 GraphStep.mulStep))
  have t : Seq [] (imp (conj (succAt 4 5) (conj (mul 141 4 147) (rise 147 141 149)))
      (mul 141 5 149)) :=
    castSeq ((((Seq.mp.liftTree g).inst 141 (by decide +kernel)).inst 147
      (by decide +kernel)).inst 149 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def right : Rule (conj (succAt 4 5) (conj (mul 143 4 148) (rise 148 143 150)))
    (mul 143 5 150) := by
  have g := Tree.generalize 140 (Tree.generalize 139 (Tree.generalize 142 GraphStep.mulStep))
  have t : Seq [] (imp (conj (succAt 4 5) (conj (mul 143 4 148) (rise 148 143 150)))
      (mul 143 5 150)) :=
    castSeq ((((Seq.mp.liftTree g).inst 143 (by decide +kernel)).inst 148
      (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def bridge (d : Tree expansion) : Rule (conj (mul 140 147 148) (conj (mul 140 141 143)
    (conj (add 147 141 149) (add 148 143 150)))) (mul 140 149 150) := by
  have h : Seq [] expansion := ⟨d⟩
  have r : Seq [] (all 144 (all 145 (all 146
      (imp (conj (mul 140 147 148) (conj (mul 140 141 144)
        (conj (add 147 141 145) (add 148 144 146)))) (mul 140 145 146))))) :=
    castSeq (((h.spec.inst 147 (by decide +kernel)).inst 141 (by decide +kernel)).inst 148 (by decide +kernel)) (by decide +kernel)
  have t : Seq [] (imp (conj (mul 140 147 148) (conj (mul 140 141 143)
      (conj (add 147 141 149) (add 148 143 150)))) (mul 140 149 150)) :=
    castSeq (((r.inst 143 (by decide +kernel)).inst 149 (by decide +kernel)).inst 150 (by decide +kernel)) (by decide +kernel)
  exact t.proof

private def baseCtx := [line 4 147 148,succAt 4 5,conj addLaw start]
private def context := rise 148 143 150::rise 147 141 149::baseCtx

private def update (dist : Tree expansion) : Seq context (path 5) := by
  have p : Seq context (line 4 147 148) := Seq.top.weak.weak
  have s : Seq context (succAt 4 5) := Seq.top.weak.weak.weak
  have f : Seq context (conj addLaw start) := Seq.top.weak.weak.weak.weak
  have u : Seq context (rise 147 141 149) := Seq.top.weak
  have v : Seq context (rise 148 143 150) := Seq.top
  have a := (Seq.mp.liftTree left).mp (Seq.pair s (Seq.pair p.second.second.first u))
  have b := (Seq.mp.liftTree right).mp (Seq.pair s (Seq.pair p.second.second.second.second v))
  have c := (Seq.mp.liftTree (bridge dist)).mp (Seq.pair p.second.second.second.first
    (Seq.pair f.second.second.second (Seq.pair u.second v.second)))
  have r : Seq context (line 5 149 150) :=
    Seq.pair u.first (Seq.pair v.first (Seq.pair a (Seq.pair c b)))
  have t : Seq context (ex 148 (line 5 149 148)) := give 150 r (by decide +kernel) (by decide +kernel)
  exact give 149 t (by decide +kernel) (by decide +kernel)

private def single (dist : Tree expansion) :
    Rule (conj addLaw start) (imp (succAt 4 5) (imp (path 4) (path 5))) := by
  have p : Seq baseCtx (line 4 147 148) := Seq.top
  have f : Seq baseCtx (conj addLaw start) := Seq.top.weak.weak
  have a := (((Seq.mp.liftTree choose).mp f.first).mp p.first).mp f.second.first
  have b := (((Seq.mp.liftTree second).mp f.first).mp p.second.first).mp f.second.second.first
  have t : Seq baseCtx (path 5) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx b.weak (update dist) (fresh (by decide +kernel)) (by decide +kernel)
  have w := OpenB.hide 148 t (fresh (by decide +kernel)) (by decide +kernel)
  exact (OpenB.hide 147 w (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.intro.proof

private def inductionStep (dist : Tree expansion) :
    Rule (conj addLaw start) (Induction.step (path 0)) := by
  let Γ := [succAt 4 5,path 4,conj addLaw start]
  have h : Seq Γ (conj addLaw start) := Seq.top.weak.weak
  have k := ((Seq.mp.liftTree (single dist)).mp h).mp (Seq.top : Seq Γ (succAt 4 5))
  have e := Seq.gen 5 (k.mp (Seq.top.weak : Seq Γ (path 4))).intro (fresh (by decide +kernel))
  have t : Seq [conj addLaw start] (Induction.step (path 0)) :=
    castSeq (Seq.gen 4 e.intro (fresh (by decide +kernel))) (by decide +kernel)
  exact t.intro.proof

def linked (dist : Tree expansion) : Rule (conj addLaw start) (Induction.result (path 0)) := by
  let H := conj addLaw start
  have h : Seq [H] H := Seq.top
  have b : Seq [H] (Induction.base (path 0)) := castSeq ((Seq.mp.liftTree base).mp h.second) (by decide +kernel)
  have s : Seq [H] (Induction.step (path 0)) := ⟨inductionStep dist⟩
  have d := Induction.proof (path 0) ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact (((Seq.mp.liftTree d).mp b).mp s).intro.proof

#print axioms linked
end LTF.UD1.MulAssoc
