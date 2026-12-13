import LTF.UG2.Arity.RelUpdates

/- G14. Internal-arity restriction, adapted from integration/UG1 at eba7b8f,
LTF/UG1/RelGuard.lean. -/
/-! Semantics of guarding a universal quantifier. A padded update whose
new value satisfies the guard restricts to a small update. Conversely
each small update has a padded update satisfying the guard. -/
namespace LTF.UG2.Arity
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace RelSyntax

def condition (t v u : Nat) := all 48 (imp (update t 48 54 70 v)
  (iff (query u 60 48) (imp (guardValue 48) (query u 58 48))))
def overSmall (s d r : Nat) := all 47 (imp (smallStep s d) (query r 55 47))
def overBig (t v u : Nat) := quantify t 54 70 v u 60
def branch (s t d v r u : Nat) := imp (padData s t d v)
  (imp (condition t v u) (imp (reading 47 48 d v r u 55 58)
    (iff (overSmall s d r) (overBig t v u))))

private def args := padData 104 74 30 84
private def observations := reading 47 48 30 84 102 72 55 58
private def test := condition 74 84 72
private def low := overSmall 104 30 102
private def high := overBig 74 84 72
private def base := [observations,test,args]

private def forward : Seq base (imp low high) := by
  let c := update 74 48 54 70 84
  let Γ := c::low::base
  have m : Seq Γ c := Seq.top
  have l : Seq Γ low := Seq.top.weak
  have r : Seq Γ observations := Seq.top.weak.weak
  have e : Seq Γ test := Seq.top.weak.weak.weak
  have a : Seq Γ args := Seq.top.weak.weak.weak.weak
  have w := (Seq.mp.liftTree projectUpdate).mp a
  have z : Seq Γ (imp (guardValue 48) (query 72 58 48)) := by
    apply Seq.intro
    apply Seq.obtainEx (w.weak.mp (Seq.pair m.weak Seq.top)) _ (clearSlots (by decide)) (by decide)
    let p := conj (smallStep 104 30) (padded 47 48 30 84)
    have h : Seq (p::guardValue 48::Γ) p := Seq.top
    have t := r.spec.spec.weak.weak.mp (Seq.pair h.first.first h.second)
    exact t.first.mp (l.spec.weak.weak.mp h.first)
  have k := (e.spec.mp m).second.mp z
  exact (Seq.gen 48 k.intro (clearSlots (by decide))).intro

private def reverse : Seq base (imp high low) := by
  let c := smallStep 104 30
  let Γ := c::high::base
  have m : Seq Γ c := Seq.top
  have l : Seq Γ high := Seq.top.weak
  have r : Seq Γ observations := Seq.top.weak.weak
  have e : Seq Γ test := Seq.top.weak.weak.weak
  have a : Seq Γ args := Seq.top.weak.weak.weak.weak
  have w := ((Seq.mp.liftTree extendUpdate).mp a).mp m
  have z : Seq Γ (query 102 55 47) := by
    apply Seq.obtainEx w _ (clearSlots (by decide)) (by decide)
    let p := conj (largeStep 74 84) (padded 47 48 30 84)
    have h : Seq (p::Γ) p := Seq.top
    have t := r.spec.spec.weak.mp (Seq.pair m.first.weak h.second)
    have y := (e.spec.weak.mp h.first.first).first.mp (l.spec.weak.mp h.first.first)
    exact t.second.mp (y.mp h.first.second)
  exact (Seq.gen 47 z.intro (clearSlots (by decide))).intro

def sourceBranch : Tree (branch 104 74 30 84 102 72) :=
  (Seq.pair forward reverse).intro.intro.intro.proof

def targetBranch : Tree (branch 105 75 91 85 103 73) := by
  let t := Tree.generalize 104 (Tree.generalize 74 (Tree.generalize 30
    (Tree.generalize 84 (Tree.generalize 102 (Tree.generalize 72 sourceBranch)))))
  have h : Seq [] (branch 105 75 91 85 103 73) :=
    ((((((Seq.mp.liftTree t).inst 105 (by decide)).inst 75 (by decide)).inst 91 (by decide)).inst
      85 (by decide)).inst 103 (by decide)).inst 73 (by decide)
  exact h.proof

def guardCode := binary 1 59 54 100
def arrowCode := binary 3 60 59 58
def binderCode := binary 4 57 54 60
def guardPremise := conj (mem 54 70) (conj (mem 100 70) guardCode)
def arrowPremise := conj (mem 59 71) (conj (mem 58 71) arrowCode)
def binderPremise := conj (mem 54 70) (conj (mem 60 71) binderCode)
def guards := conj guardPremise (conj arrowPremise binderPremise)

private def equations (v u : Nat) := all 48 (imp (Tuple.maps 48 70 v)
  (conj (atomRule 48 70 u 1 (mem 45 46)) (arrowRule 48 71 u)))

private def evaluate : Rule guards (imp (equations 84 72) (condition 74 84 72)) := by
  let Γ := [update 74 48 54 70 84,equations 84 72,guards]
  have p : Seq Γ (update 74 48 54 70 84) := Seq.top
  have e : Seq Γ (equations 84 72) := Seq.top.weak
  have g : Seq Γ guards := Seq.top.weak.weak
  have m := e.spec.mp p.first
  have l : Seq Γ (imp guardPremise (iff (query 72 59 48) (guardValue 48))) :=
    (m.first.spec.inst 100 (by decide)).inst 59 (by decide)
  have r : Seq Γ (imp arrowPremise
      (iff (query 72 60 48) (imp (query 72 59 48) (query 72 58 48)))) :=
    ((m.second.inst 59 (by decide)).inst 58 (by decide)).inst 60 (by decide)
  have a := l.mp g.first
  have b := r.mp g.second.first
  have x := Seq.intro (Seq.intro ((b.first.weak.weak.mp Seq.top.weak).mp
    (a.second.weak.weak.mp Seq.top)))
  have f : Seq (imp (guardValue 48) (query 72 58 48)::Γ)
      (imp (guardValue 48) (query 72 58 48)) := Seq.top
  have y := Seq.intro (b.second.weak.mp (Seq.intro (f.weak.mp (a.first.weak.weak.mp Seq.top))))
  exact (Seq.gen 48 (Seq.pair x y).intro (clearSlots (by decide))).intro.intro.proof

def conditionLeft : Rule bigLeft (imp guards (condition 74 84 72)) := by
  have h : Seq [bigLeft] bigLeft := Seq.top
  have a := (Seq.mp.liftTree bigLeftLaws).mp h
  have k := a.weak.mp Seq.top
  have l := Seq.gen 74 (Seq.pair k.second.first k.second.second.second.first).intro
    (clearSlots (by decide +kernel))
  have b : Seq [bigLeft] (equations 84 72) :=
    Seq.gen 48 (l.inst 48 (by decide)) (clearSlots (by decide +kernel))
  exact (((Seq.mp.liftTree evaluate).mp Seq.top).mp b.weak).intro.intro.proof

def conditionRight : Rule bigRight (imp guards (condition 75 85 73)) := by
  have h : Seq [bigRight] bigRight := Seq.top
  have a := (Seq.mp.liftTree bigRightLaws).mp h
  have k := a.weak.mp Seq.top
  have l := Seq.gen 75 (Seq.pair k.second.first k.second.second.second.first).intro
    (clearSlots (by decide +kernel))
  have b : Seq [bigRight] (equations 85 73) :=
    Seq.gen 48 (l.inst 48 (by decide)) (clearSlots (by decide +kernel))
  let u := Tree.generalize 74 (Tree.generalize 84 (Tree.generalize 72 evaluate))
  have c : Seq [bigRight] (imp guards (imp (equations 85 73) (condition 75 85 73))) :=
    (((Seq.mp.liftTree u).inst 75 (by decide)).inst 85 (by decide)).inst 73 (by decide)
  exact ((c.weak.mp Seq.top).mp b.weak).intro.intro.proof

end RelSyntax
end LTF.UG2.Arity
