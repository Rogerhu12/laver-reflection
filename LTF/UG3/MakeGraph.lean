import LTF.UG3.Fiber
import LTF.UG3.Relation

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge A)
open Stage (g elt carrier)

private def innerBound : Rule Orbit.bounded (all 110 (all 111
    (imp (test 110 111) (conj (mem 110 A) (elt 111))))) := by
  have n : Seq [Orbit.bounded] (imp (natAt 110) (mem 110 A)) :=
    (Seq.top (p := Orbit.bounded)).inst 110 (by decide)
  have u : Seq [test 110 111,Orbit.bounded] (test 110 111) := Seq.top
  have d := Seq.pair (n.weak.mp u.first) u.second.first
  exact (Seq.gen 110 (Seq.gen 111 d.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

private def outerBound : Rule (conj Orbit.bounded least) (all 110 (all 111
    (imp (good 110 111) (conj (mem 110 A) (elt 111))))) := by
  let p := conj Orbit.bounded least
  have h : Seq [p] p := Seq.top
  have b := (Seq.mp.liftTree innerBound).mp h.first
  have u : Seq [good 110 111,p] (good 110 111) := Seq.top
  have d := b.spec.spec.weak.mp (h.second.spec.spec.first.weak.mp u.first)
  exact (Seq.gen 110 (Seq.gen 111 d.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def obtainLeast : Rule Orbit.bounded (ex 61 least) :=
  cut innerBound (Relation.build (test 110 111) A carrier 61 (by constructor <;> first | rfl | decide))

def obtainFilter : Rule (conj Orbit.bounded least) (ex 62 filtered) :=
  cut outerBound (Relation.build (good 110 111) A carrier 62 (by constructor <;> first | rfl | decide))

def requirements (s : Nat) := conj Orbit.bounded (conj (elt g) (function s))

/-- One recursion theorem over an arbitrary carrier map. The graph may
    contain unrelated inputs outside the carrier. -/
def build : Rule (requirements 60) (ex 61 (complete 60 61)) := by
  let p := requirements 60
  have h : Seq [p] p := Seq.top
  have q : Seq [p] (ex 61 (complete 60 61)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree obtainLeast).mp h.first) _ (fresh (by decide)) (by decide)
    have t : Seq [least,p] least := Seq.top
    have d : Seq [least,p] data :=
      Seq.pair h.second.first.weak (Seq.pair h.second.second.weak t)
    have e := (Seq.mp.liftTree obtainFilter).mp (Seq.pair h.first.weak t)
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have a : Seq [filtered,least,p] (laws 60 61) :=
      ((Seq.mp.liftTree filteredLaws).mp d.weak).mp Seq.top
    exact Seq.witness 61 ((Seq.mp.liftTree derive).mp
      (Seq.pair d.first.weak (Seq.pair d.second.first.weak a)))
  exact q.intro.proof

private def spawn : Seq [] (all 60 (imp (requirements 60) (ex 61 (complete 60 61)))) :=
  ⟨.generalize 60 build⟩

def alongColumn : Rule (requirements Descent.R) (ex Orbit.Q (complete Descent.R Orbit.Q)) := by
  let p := requirements Descent.R
  have d : Seq [] (imp p (ex 61 (complete Descent.R 61))) :=
    spawn.inst Descent.R (by decide)
  have v : Seq [p] (ex Orbit.Q (complete Descent.R Orbit.Q)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree d.proof).mp (Seq.top (p := p))) _ (fresh (by decide)) (by decide)
    apply Seq.deny (Seq.top (p := complete Descent.R 61)).weak
    exact (Seq.top (p := all Orbit.Q (neg (complete Descent.R Orbit.Q)))).inst 61 (by decide)
  exact v.intro.proof

def alongRow : Rule (requirements Right.L) (ex Right.P (complete Right.L Right.P)) := by
  let p := requirements Right.L
  have d : Seq [] (imp p (ex 61 (complete Right.L 61))) :=
    spawn.inst Right.L (by decide)
  have v : Seq [p] (ex Right.P (complete Right.L Right.P)) := by
    apply Seq.obtainEx ((Seq.mp.liftTree d.proof).mp (Seq.top (p := p))) _ (fresh (by decide)) (by decide)
    apply Seq.deny (Seq.top (p := complete Right.L 61)).weak
    exact (Seq.top (p := all Right.P (neg (complete Right.L Right.P)))).inst 61 (by decide)
  exact v.intro.proof

end LTF.UG3.Iterate
