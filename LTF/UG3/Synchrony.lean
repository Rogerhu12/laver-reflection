import LTF.UG3.TableTest
import LTF.UG3.G06

/-! Agreement of the two satisfaction relations. The assignments
are arbitrary graphs on the internal arity, including in the
reverse implication of the bounded universal test. -/
namespace LTF.UG3.Synchrony
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (RankInputs sameIn entriesAt mapsAt coordinateTest)
open G06 (entry move transports)
open EntryCanon (query)
open AtomicClause (maps raw agreement)
open TableTest (SameAt atR pair readable)
open TruthBound (stage)
open Three (fresh)
open Relativize (rel)
set_option maxRecDepth 8192

def fields := conj (atR 5) (conj (atR 6) (conj (atR 7) (pair 8 9)))
def objects := conj (pair 3 4) fields
def params := conj (Endpoint.trans 200) (conj (entriesAt 200) (conj (mapsAt 200) fields))
def coords := conj params (pair 10 11)
def point := conj coords (atR 36)
def moved := transports 5 6 10 11
def row := conj (maps 11 6 4) (conj moved agreement)
def normalized := all 10 (imp (maps 10 6 3) (ex 11 row))

private def atIndex : Rule point (sameIn 200 (move 5 10 11 36)) := by
  have h : Seq [point] point := Seq.top
  have e := h.first.first.second.first
  have x₀ : Seq [point] (imp (atR 10) (coordinateTest 200 (query 10 36 45) 36 45)) :=
    ((e.inst 10 (by decide)).inst 36 (by decide)).inst 45 (by decide)
  have x := x₀.mp h.first.second.first
  have y₀ : Seq [point] (imp (atR 11) (coordinateTest 200 (query 11 36 46) 36 46)) :=
    ((e.inst 11 (by decide)).inst 36 (by decide)).inst 46 (by decide)
  have y := y₀.mp h.first.second.second
  have z₀ : Seq [point] (imp (atR 5) (coordinateTest 200 (query 5 45 46) 45 46)) :=
    ((e.inst 5 (by decide)).inst 45 (by decide)).inst 46 (by decide)
  have z := z₀.mp h.first.first.second.second.second.first
  have b : Seq [point] (imp (entry 5 10 11 36 45 46) (pair 45 46)) := by
    have t : Seq [entry 5 10 11 36 45 46,point] (entry 5 10 11 36 45 46) := Seq.top
    exact (z.first.weak.mp t.second.second).first.intro
  let Γ := [atR 46,atR 45,point]
  have l : Seq Γ (atR 45) := Seq.top.weak
  have r : Seq Γ (atR 46) := Seq.top
  have a := readable x.weak.weak (Seq.pair h.second.weak.weak l)
  have c := readable y.weak.weak (Seq.pair h.second.weak.weak r)
  have d := readable z.weak.weak (Seq.pair l r)
  exact (TableTest.exTwo (TableTest.both a (TableTest.both c d)) b
    (fresh (by decide)) (fresh (by decide))).intro.proof

private def compare : Rule coords (sameIn 200 (conj moved agreement)) := by
  have h : Seq [coords] coords := Seq.top
  have c := h.first.second.second.second
  have e := h.first.second.first
  have v := Inward.space h.first.first (Alpha.convert h.first.first (by decide))
    (by decide) (by decide) (by decide) (by decide)
  have p : SameAt [atR 36,coords] (move 5 10 11 36) :=
    (Seq.mp.liftTree atIndex).mp (Seq.pair h.weak Seq.top)
  have t : SameAt [coords] moved :=
    Relativize.underAll (Relativize.member _ _ _) p.weak (v.down c.second.first) (fresh (by decide))
  have x : Seq [coords] (imp (atR 8) (coordinateTest 200 (query 8 22 10) 22 10)) :=
    ((e.inst 8 (by decide)).inst 22 (by decide)).inst 10 (by decide)
  have y : Seq [coords] (imp (atR 9) (coordinateTest 200 (query 9 22 11) 22 11)) :=
    ((e.inst 9 (by decide)).inst 22 (by decide)).inst 11 (by decide)
  have a := c.second.second
  have k : Seq [atR 22,coords] (atR 22) := Seq.top
  have u := readable (x.mp a.second.first).weak (Seq.pair k h.second.first.weak)
  have w := readable (y.mp a.second.second).weak (Seq.pair k h.second.second.weak)
  have q : SameAt [coords] agreement :=
    Relativize.underAll (Relativize.member _ _ _) (Relativize.equivalence u w).weak
      (v.down a.first) (fresh (by decide))
  exact (TableTest.both t q).intro.proof

private def transport : Rule stage (imp objects (imp params (sameIn 200 normalized))) := by
  let Γ := [params,objects,stage]
  have p : Seq Γ params := Seq.top
  have o : Seq Γ objects := Seq.top.weak
  have v : Seq Γ stage := Seq.top.weak.weak
  have f := p.second.second.first
  have n := o.second.second.first
  have x : Seq Γ (imp (atR 10) (imp (atR 6) (sameIn 200 (maps 10 6 3)))) :=
    ((f.inst 10 (by decide)).inst 6 (by decide)).inst 3 (by decide)
  have y : Seq Γ (imp (atR 11) (imp (atR 6) (sameIn 200 (maps 11 6 4)))) :=
    ((f.inst 11 (by decide)).inst 6 (by decide)).inst 4 (by decide)
  have a := ((Seq.mp.liftTree TruthBound.maps).mp v).mp (Seq.pair n o.first.first)
  have d : Seq Γ (imp stage (imp (pair 6 4) (all 10 (imp (maps 10 6 4) (atR 10))))) :=
    (Seq.mp.liftTree (.generalize 3 TruthBound.maps)).inst 4 (by decide +kernel)
  have b : Seq Γ (imp (maps 11 6 4) (atR 11)) :=
    ((d.mp v).mp (Seq.pair n o.first.second)).inst 11 (by decide)
  have m : Seq Γ (imp row (atR 11)) := Seq.intro (b.weak.mp Seq.top.first)
  have q : Seq (atR 11::atR 10::Γ) coords :=
    Seq.pair p.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have r := TableTest.both ((y.weak.weak.mp Seq.top).mp n.weak.weak) ((Seq.mp.liftTree compare).mp q)
  have l := Relativize.existential r (Relativize.findsWhen row m.weak (fresh (by decide)))
    (fresh (by decide))
  have s := (x.weak.mp (Seq.top (p:=atR 10))).mp n.weak
  exact (Relativize.underAll s l.weak a.spec (fresh (by decide))).intro.intro.intro.proof

private def convertTest : Rule (sameIn 200 normalized) (sameIn 200 raw) :=
  Alpha.sound 164 _ _ (by decide +kernel)

def test (u : RankInputs) : Rule stage (imp objects (sameIn 200 raw)) := by
  let Γ := [objects,stage]
  have h : Seq Γ stage := Seq.top.weak
  have o : Seq Γ objects := Seq.top
  have k : Seq Γ (imp stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have t := k.mp h
  have p : Seq Γ params := Seq.pair t (Seq.pair ((Seq.mp.liftTree u.entries200).mp t)
    (Seq.pair ((Seq.mp.liftTree u.maps200).mp t) o.second))
  have d := (((Seq.mp.liftTree transport).mp h).mp o).mp p
  exact ((Seq.mp.liftTree convertTest).mp d).intro.intro.proof

end LTF.UG3.Synchrony
