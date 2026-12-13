import LTF.UG2.Relation

/-! G15 and G16. Uniqueness is absolute among all outputs of the row.
Only the witness obtained from closure is assumed to be in the carrier. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D inSquare tests cell clean)
open Stage (elt mul)
open Relation (fresh)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Function

def equal : Tree (imp (clean 112) (imp (clean 113)
    (imp (tests D (iff (cell 112) (cell 113))) (eq 112 113)))) := by
  have h := Tree.generalize 47 (Tree.generalize 48 PairExt.compare)
  exact (((Seq.mp.liftTree (Δ := []) h).inst 112 (by decide)).inst 113 (by decide)).proof

private def compare {p q r : Formula} {Γ : List Formula}
    (a : Seq Γ (iff p r)) (b : Seq Γ (iff q r)) : Seq Γ (iff p q) :=
  Seq.pair (Seq.intro (b.second.weak.mp (a.first.weak.mp Seq.top)))
    (Seq.intro (a.second.weak.mp (b.first.weak.mp Seq.top)))

def unique : Rule (acts 110 111 112) (imp (acts 110 111 113) (eq 112 113)) := by
  let Γ := [acts 110 111 113,acts 110 111 112]
  have a : Seq Γ (acts 110 111 112) := Seq.top.weak
  have b : Seq Γ (acts 110 111 113) := Seq.top
  have d : Seq (inSquare D :: Γ) (iff (cell 112) (cell 113)) :=
    compare (a.second.spec.spec.weak.mp Seq.top) (b.second.spec.spec.weak.mp Seq.top)
  have t := Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide))) (fresh (by decide))
  exact ((((Seq.mp.liftTree equal).mp a.first).mp b.first).mp t).intro.intro.proof

def args := conj (elt 110) (elt 111)

def deterministicTree : Tree deterministic := by
  have j := Tree.generalize 112 (Tree.generalize 113 unique)
  have m : Seq [args] (all 112 (all 113
      (imp (acts 110 111 112) (imp (acts 110 111 113) (eq 112 113))))) :=
    Seq.mp.liftTree j
  exact Tree.generalize 110 (Tree.generalize 111 m.intro.proof)

private def conditions := conj law (conj onCarrier deterministic)
private def witness := conj (elt 112) (acts 110 111 112)
private def answer := conj (elt 112) (conj (mul 110 111 112)
    (all 113 (imp (mul 110 111 113) (eq 112 113))))

private def assemble : Seq [witness,args,conditions] answer := by
  let Γ := [witness,args,conditions]
  have a : Seq Γ args := Seq.top.weak
  have b : Seq Γ conditions := Seq.top.weak.weak
  have c : Seq Γ witness := Seq.top
  have v := b.first.spec.spec.mp a
  have y := v.spec.second.mp c.second
  have f : Seq Γ (iff (mul 110 111 113) (acts 110 111 113)) := v.inst 113 (by decide)
  have u := (b.second.second.spec.spec.mp a).spec.spec.mp c.second
  have z := Seq.gen 113 (Seq.intro (u.weak.mp (f.first.weak.mp Seq.top))) (fresh (by decide))
  exact Seq.pair c.first (Seq.pair y z)

def derive : Rule conditions Stage.total := by
  have c : Seq [args,conditions] conditions := Seq.top.weak
  have e := c.second.first.spec.spec.mp Seq.top
  have d : Seq [args,conditions] (ex 112 answer) :=
    Seq.obtainEx e (Seq.witness 112 assemble) (fresh (by decide)) (by simp [ex,occurs])
  have u := Seq.gen 110 (Seq.gen 111 d.intro (fresh (by decide))) (fresh (by decide))
  have r : Seq [conditions] Stage.total := Alpha.convert u (by decide)
  exact r.intro.proof

end Function

def single : Rule products deterministic :=
  (Seq.mp.liftTree (Δ := [products]) Function.deterministicTree).intro.proof

def total : Rule ready Stage.total := by
  have h : Seq [ready] ready := Seq.top
  exact ((Seq.mp.liftTree Function.derive).mp (Seq.pair h.first.second h.second)).intro.proof

end LTF.UG2
