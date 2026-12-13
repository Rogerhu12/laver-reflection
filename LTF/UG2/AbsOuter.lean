import LTF.UG2.AbsoluteRank
import LTF.UG2.RelativeCell

/-! Bounded parts of the local graph certificate. The domain and
range variables of a successful lookup are both in the ambient rank.
This also treats the unguarded output in the agreement clauses. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.UG2.Relation (fresh)
open EntryCanon (query)
open Descent (edge)
open Relativize (rel bounded boundedEx arrow negative together equiv ident)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def edgeIn : Seq [] (all 253 (all 254 (all 255 (imp region (imp (here 253)
    (imp (edge 253 254 255) (bothHere 254 255))))))) := by
  let Γ := [edge 253 254 255,here 253,region]
  have a := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have b : Seq Γ (iff (query 253 254 255) (edge 253 254 255)) :=
    (((Seq.mp.liftTree a).inst 253 (by decide)).inst 254 (by decide)).inst 255 (by decide)
  have d : Seq Γ (imp (query 253 254 255) (bothHere 254 255)) :=
    ((Seq.mp.liftTree queryIn.proof).spec.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak
  have z := d.mp (b.second.mp Seq.top)
  exact ⟨.generalize 253 (.generalize 254 (.generalize 255 z.intro.intro.intro.proof))⟩

def edgeRead : Seq [] (all 253 (all 254 (all 255 (imp region (imp (here 253)
    (imp (bothHere 254 255) (reads (edge 253 254 255)))))))) := by
  let Γ := [bothHere 254 255,here 253,region]
  have r : Seq Γ region := Seq.top.weak.weak
  have t := Tree.generalize 101 RelativeCell.allEntries.proof
  have z : Seq Γ (imp (conj (Stable.closed 250) (conj (here 253) (bothHere 254 255)))
      (reads (edge 253 254 255))) :=
    ((((Seq.mp.liftTree t).inst 250 (by decide)).inst 253 (by decide)).inst 254
      (by decide)).inst 255 (by decide)
  have d := z.mp (Seq.pair r.first (Seq.pair Seq.top.weak Seq.top))
  exact ⟨.generalize 253 (.generalize 254 (.generalize 255 d.intro.intro.intro.proof))⟩

def ordinalRead : Rule region (imp (here 36) (reads (Small.ordinal 36))) := by
  let Γ := [here 36,region]
  have r : Seq Γ region := Seq.top.weak
  have a : Seq Γ (imp (here 36) (reads (Endpoint.trans 36))) :=
    ((Seq.mp.liftTree (.generalize 64 LimitTest.trans)).inst 36 (by decide)).mp r
  have u : Seq Γ (downAt 36 64) :=
    ((Seq.mp.liftTree down.proof).inst 36 (by decide)).inst 64 (by decide)
  have h := ((u.mp r).mp Seq.top).weak.mp Seq.top
  have w := ((Seq.mp.liftTree LimitTest.trans).mp r).weak.mp h
  have d : Seq Γ (reads (Small.ordinal 36)) :=
    together (a.mp Seq.top) (bounded 64 (fresh (by decide)) h (ident _) w)
  exact d.intro.intro.proof

def coverRead : Rule region (imp (here 35) (imp (here 36) (imp (here 39)
    (reads (Small.covers 35 36 39))))) := by
  let Γ := [here 39,here 36,here 35,region]
  have r : Seq Γ region := Seq.top.weak.weak.weak
  have u : Seq Γ (downAt 35 27) :=
    ((Seq.mp.liftTree down.proof).inst 35 (by decide)).inst 27 (by decide)
  have a : Seq Γ (imp region (imp (here 39)
      (imp (edge 39 27 2) (bothHere 27 2)))) :=
    (((Seq.mp.liftTree edgeIn.proof).inst 39 (by decide)).inst 27 (by decide)).inst 2 (by decide)
  have b : Seq Γ (imp region (imp (here 39) (imp (bothHere 27 2)
      (reads (edge 39 27 2))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 39 (by decide)).inst 27 (by decide)).inst 2 (by decide)
  have m := ((u.mp r).mp Seq.top.weak.weak).weak.mp Seq.top
  have n : Seq (edge 39 27 2::mem 27 35::Γ) (here 2) :=
    (((a.mp r).mp Seq.top).weak.weak.mp Seq.top).second
  have e := ((b.mp r).mp Seq.top).weak.weak.mp (Seq.pair m.weak (Seq.top (p := here 2)))
  have v : Seq Γ (reads (Small.covers 35 36 39)) :=
    bounded 27 (fresh (by decide)) m (ident _)
      (boundedEx 2 (fresh (by decide)) n e (ident _))
  exact v.intro.intro.intro.intro.proof

private def motion : Rule region (imp (here 39) (imp (here 100)
    (reads (Small.motion 39)))) := by
  let Γ := [here 100,here 39,region]
  have r : Seq Γ region := Seq.top.weak.weak
  have a : Seq Γ (downAt 100 101) :=
    ((Seq.mp.liftTree down.proof).inst 100 (by decide)).inst 101 (by decide)
  have b : Seq Γ (imp region (imp (here 39) (imp (bothHere 101 101)
      (reads (edge 39 101 101))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 39 (by decide)).inst 101 (by decide)).inst 101
      (by decide)
  have m := ((a.mp r).mp Seq.top).weak.mp Seq.top
  have e := ((b.mp r).mp Seq.top.weak).weak.mp (Seq.pair m m)
  have d : Seq Γ (reads (Small.motion 39)) :=
    boundedEx 101 (fresh (by decide)) m (ident _) (negative e)
  exact d.intro.intro.intro.proof

private def escape : Rule region (imp (here 39) (reads (Small.out 39))) := by
  let Γ := [here 39,region]
  have r : Seq Γ region := Seq.top.weak
  have a : Seq Γ (imp region (imp (here 39) (imp (edge 39 102 103) (bothHere 102 103)))) :=
    (((Seq.mp.liftTree edgeIn.proof).inst 39 (by decide)).inst 102 (by decide)).inst 103
      (by decide)
  have b : Seq Γ (imp region (imp (here 39) (imp (bothHere 102 103)
      (reads (edge 39 102 103))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 39 (by decide)).inst 102 (by decide)).inst 103
      (by decide)
  have t : Seq (Small.exitAt 39::Γ) (Small.exitAt 39) := Seq.top
  have d := ((a.mp r).mp Seq.top).weak.mp t.second.first
  have e := ((b.mp r).mp Seq.top).weak.mp Seq.top
  have v : Seq Γ (reads (Small.out 39)) :=
    twoEx 102 103 (fresh (by decide)) (fresh (by decide)) rfl d
      (together (ident _) (together e (ident _)))
  exact v.intro.intro.proof

def cutsRead : Rule region (imp (here 35) (imp (here 39) (reads (Small.cuts 35 39)))) := by
  let Γ := [here 39,here 35,region]
  have r : Seq Γ region := Seq.top.weak.weak
  have b : Seq Γ (here 35) := Seq.top.weak
  have a : Seq Γ (downAt 35 100) :=
    ((Seq.mp.liftTree down.proof).inst 35 (by decide)).inst 100 (by decide)
  have t : Seq (Small.le 100 35::Γ) (here 100) := by
    let Δ := neg (here 100)::Small.le 100 35::Γ
    have n : Seq Δ (neg (here 100)) := Seq.top
    have f : Seq Δ (Small.le 100 35) := Seq.top.weak
    have m : Seq Δ (neg (mem 100 35)) :=
      Seq.deny (((a.mp r).mp b).weak.weak.weak.mp Seq.top) n.weak
    exact Seq.raa b.weak.weak (eqMove (f.mp m) n rfl)
  have u := (((Seq.mp.liftTree motion).mp r).mp Seq.top).weak.mp t
  have v := ((Seq.mp.liftTree escape).mp r).mp Seq.top
  have d : Seq Γ (reads (Small.cuts 35 39)) :=
    bounded 100 (fresh (by decide)) t (ident _) (arrow u v.weak)
  exact d.intro.intro.intro.proof

def describeRead : Rule region (imp (here 40) (imp (here 33) (imp (here 39)
    (reads (Height.describes 40 33 39))))) := by
  let Γ := [here 39,here 33,here 40,region]
  have r : Seq Γ region := Seq.top.weak.weak.weak
  have w : Seq Γ (here 40) := Seq.top.weak.weak
  have p : Seq Γ (downAt 40 15) :=
    ((Seq.mp.liftTree down.proof).inst 40 (by decide)).inst 15 (by decide)
  have q : Seq Γ (downAt 40 16) :=
    ((Seq.mp.liftTree down.proof).inst 40 (by decide)).inst 16 (by decide)
  have g : Seq (Height.inSquare 40::Γ) (Height.inSquare 40) := Seq.top
  have m := Seq.pair (((p.mp r).mp w).weak.mp g.first) (((q.mp r).mp w).weak.mp g.second)
  have a : Seq Γ (imp region (imp (here 39)
      (imp (edge 39 15 18) (bothHere 15 18)))) :=
    (((Seq.mp.liftTree edgeIn.proof).inst 39 (by decide)).inst 15 (by decide)).inst 18 (by decide)
  have b : Seq Γ (imp region (imp (here 39) (imp (bothHere 15 18)
      (reads (edge 39 15 18))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 39 (by decide)).inst 15 (by decide)).inst 18 (by decide)
  have c : Seq Γ (imp region (imp (here 33) (imp (bothHere 15 16)
      (reads (edge 33 15 16))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 33 (by decide)).inst 15 (by decide)).inst 16 (by decide)
  have n : Seq (edge 39 15 18::Height.inSquare 40::Γ) (here 18) :=
    (((a.mp r).mp Seq.top).weak.weak.mp Seq.top).second
  have e := ((b.mp r).mp Seq.top).weak.weak.mp (Seq.pair m.first.weak (Seq.top (p := here 18)))
  have s := ((c.mp r).mp Seq.top.weak).weak.mp m
  have d : Seq (Height.inSquare 40::Γ) (reads (Height.memberOfValue 39)) :=
    boundedEx 18 (fresh (by decide)) n e (ident _)
  have v : Seq Γ (reads (Height.describes 40 33 39)) :=
    twoAll 15 16 (fresh (by decide)) (fresh (by decide)) rfl m (ident _) (equiv s d)
  exact v.intro.intro.intro.intro.proof

def agreementRead : Rule region (imp (here 68) (imp (here 39) (imp (here 74)
    (reads (Small.agreesAt 68 39 74))))) := by
  let Γ := [here 74,here 39,here 68,region]
  have r : Seq Γ region := Seq.top.weak.weak.weak
  have a : Seq Γ (downAt 68 104) :=
    ((Seq.mp.liftTree down.proof).inst 68 (by decide)).inst 104 (by decide)
  have t := ((a.mp r).mp Seq.top.weak.weak).weak.mp Seq.top
  have x : Seq Γ (imp region (imp (here 39) (imp (edge 39 104 105) (bothHere 104 105)))) :=
    (((Seq.mp.liftTree edgeIn.proof).inst 39 (by decide)).inst 104 (by decide)).inst 105
      (by decide)
  have y : Seq Γ (imp region (imp (here 74) (imp (edge 74 104 105) (bothHere 104 105)))) :=
    (((Seq.mp.liftTree edgeIn.proof).inst 74 (by decide)).inst 104 (by decide)).inst 105
      (by decide)
  have u : Seq Γ (imp region (imp (here 39) (imp (bothHere 104 105)
      (reads (edge 39 104 105))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 39 (by decide)).inst 104 (by decide)).inst 105
      (by decide)
  have v : Seq Γ (imp region (imp (here 74) (imp (bothHere 104 105)
      (reads (edge 74 104 105))))) :=
    (((Seq.mp.liftTree edgeRead.proof).inst 74 (by decide)).inst 104 (by decide)).inst 105
      (by decide)
  have m : Seq (edge 39 104 105::mem 104 68::Γ) (here 105) :=
    (((x.mp r).mp Seq.top.weak).weak.weak.mp Seq.top).second
  have n : Seq (edge 74 104 105::mem 104 68::Γ) (here 105) :=
    (((y.mp r).mp Seq.top).weak.weak.mp Seq.top).second
  have f := ((u.mp r).mp Seq.top.weak).weak.weak.mp (Seq.pair t.weak (Seq.top (p := here 105)))
  have g := ((v.mp r).mp Seq.top).weak.weak.mp (Seq.pair t.weak (Seq.top (p := here 105)))
  have d : Seq Γ (reads (Small.agreesAt 68 39 74)) :=
    bounded 104 (fresh (by decide)) t (ident _)
      (RankTest.bilateral 105 (fresh (by decide)) m n f g)
  exact d.intro.intro.intro.intro.proof

end LTF.UG2.Absolute
