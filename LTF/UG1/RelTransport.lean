import LTF.UG1.RelTuple

/-! Trim the transported assignment, retaining all earlier coordinates.
The image of the last coordinate is obtained by uniqueness for j. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Coordinate (total single singleAt)

def entry (f s t i x y : Nat) := conj (query s i x) (conj (query t i y) (query f x y))
def move (f s t i : Nat) := ex 45 (ex 46 (entry f s t i 45 46))
def transports (f n s t : Nat) := all 36 (imp (mem 36 n) (move f s t 36))
def ambientTuple := conj (Tuple.maps 75 70 85) (transports 86 70 74 75)
def inputTuple := Tuple.maps 104 100 30
def outputTuple := conj (Tuple.maps 105 100 91) (transports 53 100 104 105)
def control := conj (succAt 100 70) (conj inside (conj image
  (conj (total 86 84) (conj localMap (Tuple.maps 53 30 91)))))
def parameters := conj control (conj inputTuple (conj (padded 104 74 30 84) ambientTuple))

private def lastCell : Rule parameters (query 75 100 91) := by
  have h : Seq [parameters] parameters := Seq.top
  have a := h.first
  have s := h.second.second.first
  have m := h.second.second.second
  let t := Tree.generalize 10 (Tree.generalize 11 (Tree.generalize 5
    (Tree.generalize 6 (Tree.generalize 3 Coordinate.coordinate))))
  have v : Seq [parameters] (imp (total 74 70) (imp (total 86 84)
      (imp (transports 86 70 74 75) (all 36 (all 51 (all 52 (imp
        (conj (mem 36 70) (conj (mem 51 84) (conj (query 74 36 51) (query 86 51 52))))
        (query 75 36 52)))))))) :=
    (((((Seq.mp.liftTree t).inst 74 (by decide +kernel)).inst 75 (by decide +kernel)).inst 86
      (by decide +kernel)).inst 70 (by decide +kernel)).inst 84 (by decide +kernel)
  have u := ((v.mp s.first.first.second).mp a.second.second.second.first).mp m.second
  have l : Seq [parameters] (imp (conj (mem 100 70) (conj (mem 30 84)
      (conj (query 74 100 30) image))) (query 75 100 91)) :=
    ((u.inst 100 (by decide +kernel)).inst 30 (by decide +kernel)).inst 91 (by decide +kernel)
  have i := (Seq.mp.liftTree newIndex).mp a.first
  exact (l.mp (Seq.pair i (Seq.pair a.second.first.first
    (Seq.pair s.second.first a.second.second.first)))).intro.proof

def trimmed (t n r : Nat) := conj (graph r n) (agreesOn r t n)

def trim : Rule (total 52 51) (ex 53 (trimmed 52 51 53)) := by
  let Γ := [Truncated.definition,total 52 51]
  have h : Seq Γ Truncated.definition := Seq.top
  have u : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) :=
    h.inst 36 (by decide +kernel)
  have c := Seq.gen 36 (Seq.intro (u.first.weak.mp Seq.top).second) (clearSlots (by decide +kernel))
  have a := (Seq.mp.liftTree Truncated.lookup).mp h
  have t := ((Seq.mp.liftTree TruncatedMap.preserves).mp a).mp Seq.top.weak
  have d : Seq Γ (trimmed 52 51 53) := Seq.pair (Seq.pair c t) a
  have z : Seq [total 52 51] (ex 53 (trimmed 52 51 53)) :=
    Seq.obtainEx (Seq.mp.liftTree Truncated.separate) (Seq.witness 53 d)
      (clearSlots (by decide +kernel)) (by decide +kernel)
  exact z.intro.proof

private def firstPart : Rule parameters (ex 105 (trimmed 75 100 105)) := by
  have h : Seq [parameters] parameters := Seq.top
  have a := h.second.second.second.first.first.second
  have s : Seq [parameters] (succMember 36) := h.first.first.inst 36 (by decide +kernel)
  have i : Seq [mem 36 100,parameters] (mem 36 70) :=
    s.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))
  have f := Seq.gen 36 (a.spec.weak.mp i).intro (clearSlots (by decide +kernel))
  have v : Seq [parameters] (imp (total 75 100) (ex 53 (trimmed 75 100 53))) :=
    ((Seq.mp.liftTree (Tree.generalize 52 (Tree.generalize 51 trim))).inst 75
      (by decide +kernel)).inst 100 (by decide +kernel)
  have y : Seq [parameters] (ex 105 (trimmed 75 100 105)) := fastConvert (v.mp f) (by decide +kernel)
  exact y.intro.proof

private def trimmedTarget := trimmed 75 100 105
private def coordinate : Rule parameters (imp trimmedTarget (transports 53 100 104 105)) := by
  let Γ := [mem 36 100,trimmedTarget,parameters]
  have i : Seq Γ (mem 36 100) := Seq.top
  have h : Seq Γ parameters := Seq.top.weak.weak
  have d : Seq Γ trimmedTarget := Seq.top.weak
  have n : Seq Γ (succMember 36) := h.first.first.inst 36 (by decide +kernel)
  have k := n.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have s : Seq Γ (imp (mem 36 100) (all 38 (iff (query 104 36 38) (query 74 36 38)))) :=
    h.second.second.first.second.second.inst 36 (by decide +kernel)
  have t : Seq Γ (imp (mem 36 100) (all 38 (iff (query 105 36 38) (query 75 36 38)))) :=
    d.second.inst 36 (by decide +kernel)
  have a : Seq Γ (iff (query 104 36 45) (query 74 36 45)) := (s.mp i).inst 45 (by decide +kernel)
  have b : Seq Γ (iff (query 105 36 46) (query 75 36 46)) := (t.mp i).inst 46 (by decide +kernel)
  have r : Seq Γ (imp (query 104 36 45) (mem 45 30)) :=
    h.second.first.second.spec.inst 45 (by decide +kernel)
  have f : Seq Γ (imp (mem 45 30) (all 38 (iff (query 53 45 38) (query 86 45 38)))) :=
    h.first.second.second.second.second.first.second.inst 45 (by decide +kernel)
  have y : Seq Γ (move 53 104 105 36) := by
    apply Seq.obtainEx (h.second.second.second.second.spec.mp k) _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := entry 86 74 75 36 45 46
    let Δ := p::ex 46 p::Γ
    have w : Seq Δ p := Seq.top
    have x := a.second.weak.weak.mp w.first
    have u := b.second.weak.weak.mp w.second.first
    have z : Seq Δ (iff (query 53 45 46) (query 86 45 46)) :=
      (f.weak.weak.mp (r.weak.weak.mp x)).inst 46 (by decide +kernel)
    exact Seq.witness 45 (Seq.witness 46 (Seq.pair x (Seq.pair u (z.second.mp w.second.second))))
  exact (Seq.gen 36 y.intro (clearSlots (by decide +kernel))).intro.intro.proof

private def bounded := conj (graph 105 100) (conj (transports 53 100 104 105)
  (Tuple.maps 53 30 91))

private def targetRange : Rule bounded (Tuple.maps 105 100 91) := by
  have h : Seq [bounded] bounded := Seq.top
  have u : Seq [bounded] (domainAt 105 100 36 37) :=
    ((((Seq.mp.liftTree inputAt).inst 105 (by decide +kernel)).inst 100 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  have s : Seq [bounded] (imp (total 105 100) (single 105 100)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 105 (by decide +kernel)).inst 100 (by decide +kernel)
  have m := (u.mp h.first).weak.mp Seq.top
  have k := ((s.mp h.first.second).spec.weak.mp m)
  let Γ := [query 105 36 37,bounded]
  have e : Seq Γ (imp (query 105 36 46) (imp (query 105 36 37) (eq 46 37))) :=
    (k.inst 46 (by decide +kernel)).inst 37 (by decide +kernel)
  have r : Seq Γ (imp (query 53 45 46) (mem 46 91)) :=
    (h.second.second.second.weak.inst 45 (by decide +kernel)).inst 46 (by decide +kernel)
  have b : Seq Γ (mem 37 91) := by
    apply Seq.obtainEx (h.second.first.spec.weak.mp m) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := entry 53 104 105 36 45 46
    have w : Seq (p::ex 46 p::Γ) p := Seq.top
    have a := (e.weak.weak.mp w.second.first).mp Seq.top.weak.weak
    exact eqMove a (r.weak.weak.mp w.second.second) rfl
  have g := Seq.gen 36 (Seq.gen 37 b.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  exact (Seq.pair h.first g).intro.proof

/-- The same t witnesses the transported tuple and restriction of
the ambient tuple t⁺. No uniform choice over source assignments. -/
def trimTuple : Rule parameters (ex 105 (conj outputTuple (padded 105 75 91 85))) := by
  let Γ := [trimmedTarget,parameters]
  have h : Seq Γ parameters := Seq.top.weak
  have d : Seq Γ trimmedTarget := Seq.top
  have a := ((Seq.mp.liftTree coordinate).mp h).mp d
  have m := (Seq.mp.liftTree targetRange).mp
    (Seq.pair d.first (Seq.pair a h.first.second.second.second.second.second))
  have p : Seq Γ (padded 105 75 91 85) := Seq.pair h.second.second.second.first
    (Seq.pair ((Seq.mp.liftTree lastCell).mp h) d.second)
  have z : Seq [parameters] (ex 105 (conj outputTuple (padded 105 75 91 85))) :=
    Seq.obtainEx ((Seq.mp.liftTree firstPart).mp Seq.top)
      (Seq.witness 105 (Seq.pair (Seq.pair m a) p)) (clearSlots (by decide +kernel)) (by decide +kernel)
  exact z.intro.proof

end LTF.UG1.Rel
