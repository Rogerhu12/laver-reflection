import LTF.UG3.TableTest

namespace LTF.UG3.TableTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (sameIn coordinateTest pairsAt entriesAt mapsAt RankInputs)
open TruthBound (stage objects)
open EntryCanon (query)
open AtomicClause (maps)
open Relativize (equivalence underAll)
open Three (fresh)
set_option maxRecDepth 8192

def assignments := all 10 (imp (maps 10 6 3) (atR 10))
def accessible := conj (Endpoint.trans 200) (conj (pairsAt 200) (conj (entriesAt 200)
  (conj (mapsAt 200) assignments)))
def fixed := conj accessible (conj (objects 3) (atR 8))
def assignment := conj fixed (atR 10)

def establish (u : RankInputs) : Rule stage (imp (objects 3) (imp (atR 8) fixed)) := by
  let Γ := [atR 8,objects 3,stage]
  have h : Seq Γ stage := Seq.top.weak.weak
  have o : Seq Γ (objects 3) := Seq.top.weak
  have c : Seq Γ (imp stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have t := c.mp h
  have e := (Seq.mp.liftTree u.entries200).mp t
  have m := (Seq.mp.liftTree u.maps200).mp t
  have p := (Seq.mp.liftTree u.pairs200).mp t
  have a := ((Seq.mp.liftTree TruthBound.maps).mp h).mp (Seq.pair o.first o.second.first)
  have z : Seq Γ accessible := Seq.pair t (Seq.pair p (Seq.pair e (Seq.pair m a)))
  exact (Seq.pair z (Seq.pair o Seq.top)).intro.intro.intro.intro.proof

private def typed := TruthBound.typed 3 8
private def shape := conj (mem 37 7) (conj (maps 49 6 3) (Ordered.op 34 37 49))

private def insideTable : Rule fixed (imp (mem 34 8) (atR 34)) := by
  have h : Seq [fixed] fixed := Seq.top
  have v : Seq [fixed] (imp (atR 8) (all 41 (imp (mem 41 8) (atR 41)))) :=
    h.first.first.inst 8 (by decide)
  exact ((v.mp h.second.second).inst 34 (by decide)).intro.proof

private def admissible : Rule fixed (imp (atR 34) (sameIn 200 (ex 37 (ex 49 shape)))) := by
  let Γ := [atR 34,fixed]
  have h : Seq Γ fixed := Seq.top.weak
  have j : Seq Γ (imp (atR 34) (coordinateTest 200 (Ordered.op 34 37 49) 37 49)) :=
    ((h.first.second.first.inst 34 (by decide)).inst 37 (by decide)).inst 49 (by decide)
  have k := j.mp (Seq.top : Seq Γ (atR 34))
  have b : Seq Γ (imp shape (pair 37 49)) := by
    have u : Seq (shape::Γ) shape := Seq.top
    exact (k.first.weak.mp u.second.second).first.intro
  have m : Seq Γ (imp (atR 49) (imp (atR 6) (sameIn 200 (maps 49 6 3)))) :=
    ((h.first.second.second.second.first.inst 49 (by decide)).inst 6 (by decide)).inst 3 (by decide)
  let Δ := atR 49::atR 37::Γ
  have y : Seq Δ (pair 37 49) := Seq.pair Seq.top.weak Seq.top
  have d : SameAt Δ (maps 49 6 3) := (m.weak.weak.mp y.second).mp h.second.first.first.weak.weak
  have z : SameAt Δ shape := both (Relativize.member 200 37 7)
    (both d (readable k.weak.weak y))
  exact (exTwo z b (fresh (by decide)) (fresh (by decide))).intro.intro.proof

def wellFormed : Rule fixed (sameIn 200 typed) := by
  have z : Seq [atR 34,fixed] (sameIn 200 (ex 37 (ex 49 shape))) :=
    ((Seq.mp.liftTree admissible).mp Seq.top.weak).mp Seq.top
  have a : Seq [fixed] (imp (mem 34 8) (atR 34)) := ⟨insideTable⟩
  exact (underAll (Relativize.member 200 34 8) z.weak a (fresh (by decide))).intro.proof

def atomic (p : Formula) := ex 45 (ex 46 (conj (query 10 50 45) (conj (query 10 51 46) p)))
def point := conj (entriesAt 200) (three 10 50 51)

def atomicAbs {p : Formula} (test : SameAt [] p) : Rule point (sameIn 200 (atomic p)) := by
  have h : Seq [point] point := Seq.top
  have a : Seq [point] (imp (atR 10) (coordinateTest 200 (query 10 50 45) 50 45)) :=
    ((h.first.inst 10 (by decide)).inst 50 (by decide)).inst 45 (by decide)
  have b : Seq [point] (imp (atR 10) (coordinateTest 200 (query 10 51 46) 51 46)) :=
    ((h.first.inst 10 (by decide)).inst 51 (by decide)).inst 46 (by decide)
  have z := a.mp h.second.first
  have w := b.mp h.second.first
  let q := conj (query 10 50 45) (conj (query 10 51 46) p)
  have k : Seq [q,point] q := Seq.top
  have e := Seq.pair (z.first.weak.mp k.first).first.second
    (w.first.weak.mp k.second.first).first.second
  let Δ := [atR 46,atR 45,point]
  have l : Seq Δ (pair 50 45) := Seq.pair h.second.second.first.weak.weak Seq.top.weak
  have r : Seq Δ (pair 51 46) := Seq.pair h.second.second.second.weak.weak Seq.top
  have u : SameAt Δ p := Seq.mp.liftTree test.proof
  have d := both (readable z.weak.weak l) (both (readable w.weak.weak r) u)
  exact (exTwo d e.intro (fresh (by decide)) (fresh (by decide))).intro.proof

private def offData := conj (entriesAt 200) (three 10 11 50)

private def off : Rule offData (sameIn 200 (Three.off 50 10 11)) := by
  have h : Seq [offData] offData := Seq.top
  have u : Seq [offData] (imp (atR 10) (coordinateTest 200 (query 10 70 71) 70 71)) :=
    ((h.first.inst 10 (by decide)).inst 70 (by decide)).inst 71 (by decide)
  have v : Seq [offData] (imp (atR 11) (coordinateTest 200 (query 11 70 71) 70 71)) :=
    ((h.first.inst 11 (by decide)).inst 70 (by decide)).inst 71 (by decide)
  have x := u.mp h.second.first
  have y := v.mp h.second.second.first
  let q := conj (neg (eq 70 50)) (query 10 70 71)
  have b : Seq [q,offData] q := Seq.top
  have a := (x.first.weak.mp b.second).first.intro
  let Δ := [atR 71,atR 70,offData]
  have m : Seq Δ (pair 70 71) := Seq.pair Seq.top.weak Seq.top
  have e := both (Relativize.deny (Relativize.equal 200 70 50)) (readable x.weak.weak m)
  have z := implies e (readable y.weak.weak m)
  exact (allTwo z a (fresh (by decide)) (fresh (by decide))).intro.proof

def quantData := conj assignment (pair 50 51)

def quantAbs : Rule quantData (sameIn 200 (Three.each 3 8 10 50 51)) := by
  have h : Seq [quantData] quantData := Seq.top
  have t := h.first.first.first
  have v := t.second.second
  have a : Seq [quantData] (imp (atR 11) (imp (atR 6) (sameIn 200 (maps 11 6 3)))) :=
    ((v.second.first.inst 11 (by decide)).inst 6 (by decide)).inst 3 (by decide)
  have b : Seq [quantData] (imp (maps 11 6 3) (atR 11)) := v.second.second.inst 11 (by decide)
  have k : Seq [quantData] (imp (atR 8) (coordinateTest 200 (query 8 51 11) 51 11)) :=
    ((v.first.inst 8 (by decide)).inst 51 (by decide)).inst 11 (by decide)
  let Δ := [atR 11,quantData]
  have l : Seq Δ (atR 11) := Seq.top
  have c := h.first.first.second
  have w := (a.weak.mp l).mp c.first.first.weak
  have m : Seq Δ offData := Seq.pair v.first.weak
    (Seq.pair h.first.second.weak (Seq.pair l h.second.first.weak))
  have eqv := both w ((Seq.mp.liftTree off).mp m)
  have z := readable (k.mp c.second).weak (Seq.pair h.second.second.weak l)
  have r : Seq [quantData] (imp (Three.switched 3 50 10 11) (atR 11)) :=
    Seq.intro (b.weak.mp Seq.top.first)
  exact (underAll eqv z.weak r (fresh (by decide))).intro.proof

end LTF.UG3.TableTest
