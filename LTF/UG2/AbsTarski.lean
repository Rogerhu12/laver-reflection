import LTF.UG2.AbsGenerated
import LTF.UG2.AbsValue

/-! G14. Absolute Tarski clauses. The theorem for all assignments
uses the rank bound for arbitrary maps. Each assignment and all syntax
codes are still set variables inside the Hilbert derivation. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open AtomicClause (maps sat₀ sat₁)

private def given := conj model (conj (objects 3) (here 8))
private def shape := conj (mem 37 7) (conj (maps 49 6 3) (op 34 37 49))

private def typed : Rule given (reads (TruthBound.typed 3 8)) := by
  let Γ := [mem 34 8,given]
  have h : Seq Γ given := Seq.top.weak
  have g := h.first.first.first
  have a := ((((Seq.mp.liftTree ((down.inst 8 (by decide)).inst 34 (by decide)).proof).mp g).mp h.second.second).mp Seq.top)
  have d : Seq (shape::Γ) (bothHere 37 49) :=
    ((((Seq.mp.liftTree (((pairIn.inst 34 (by decide)).inst 37 (by decide)).inst 49 (by decide)).proof).mp g.weak).mp a.weak).mp Seq.top.second.second)
  have w : Seq (bothHere 37 49::Γ) (bothHere 37 49) := Seq.top
  have t := h.second.first
  have m := ((((Seq.mp.liftTree (((mapRead.inst 49 (by decide)).inst 6 (by decide)).inst 3 (by decide)).proof).mp g.weak).mp w.second).mp (Seq.pair t.first.weak t.second.first.weak))
  have p := ((((Seq.mp.liftTree (((pairRead.inst 34 (by decide)).inst 37 (by decide)).inst 49 (by decide)).proof).mp g.weak).mp a.weak).mp w)
  have s : Seq (bothHere 37 49::Γ) (reads shape) :=
    together (ident (mem 37 7)) (together m p)
  have e := twoEx 37 49 (fresh (by decide +kernel)) (fresh (by decide +kernel)) (by decide) d s
  exact (bounded 34 (fresh (by decide +kernel)) a (ident _) e).intro.proof

private def answer (x : Nat) := query 8 x 210
private def step := CodeLaws.matrix 50 210 211 3 (query 8 51 211)
private def rows := conj
  (clause 6 6 (stamped 0) (iff (answer 52) (TupleAtom.atom eq 210 50 51)))
  (conj (clause 6 6 (stamped 1) (iff (answer 52) (TupleAtom.atom mem 210 50 51)))
  (conj (singleClause (iff (answer 52) (neg (answer 50))))
  (conj (clause 7 7 (stamped 3) (iff (answer 52) (imp (answer 50) (answer 51))))
    (clause 6 7 (stamped 4) (iff (answer 52) step)))))

private def ctx := [here 210,given]

private def singleAnswer : Seq (two::ctx) (reads (iff (answer 52) (neg (answer 50)))) := by
  have h : Seq (two::ctx) given := Seq.top.weak.weak
  have t : Seq (two::ctx) two := Seq.top
  have a := ((((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 50 (by decide)).inst 210 (by decide)).proof).mp h.first.first.first).mp h.second.second).mp (Seq.pair t.first Seq.top.weak))
  have b := ((((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 52 (by decide)).inst 210 (by decide)).proof).mp h.first.first.first).mp h.second.second).mp (Seq.pair t.second Seq.top.weak))
  exact equiv b (negative a)

private def tested : Rule given (imp (here 210) (reads rows)) := by
  have k : Seq ctx given := Seq.top.weak
  have h := k.first
  have d := k.second.first
  have u := indices h.first.first d.first d.second.second
  have f : Fresh 50 ctx := fresh (by decide +kernel)
  have g : Fresh 51 ctx := fresh (by decide +kernel)
  have r : Fresh 52 ctx := fresh (by decide +kernel)
  have t : Seq (three::ctx) three := Seq.top
  have s : Seq (three::ctx) (here 210) := Seq.top.weak
  have m := h.first.first
  have x := ((((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 50 (by decide)).inst 210 (by decide)).proof).mp m.weak).mp k.second.second.weak).mp (Seq.pair t.first s))
  have y := ((((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 51 (by decide)).inst 210 (by decide)).proof).mp m.weak).mp k.second.second.weak).mp (Seq.pair t.second.first s))
  have z := ((((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 52 (by decide)).inst 210 (by decide)).proof).mp m.weak).mp k.second.second.weak).mp (Seq.pair t.second.second s))
  have ij := Seq.pair t.first t.second.first
  have l := (((Seq.mp.liftTree valueEq).mp m.weak).mp s).mp ij
  have v := (((Seq.mp.liftTree valueMem).mp m.weak).mp s).mp ij
  have w := ((((Seq.mp.liftTree allValue).mp m.weak).mp
    (Seq.pair d.first.weak d.second.first.weak)).mp (Seq.pair k.second.second.weak s)).mp ij
  have a := threeRead f g r ((Seq.mp.liftTree eqTest).mp h)
    (u.first.weak.mp Seq.top) (u.second.first.weak.mp Seq.top) (equiv z l)
  have b := threeRead f g r ((Seq.mp.liftTree memTest).mp h)
    (u.first.weak.mp Seq.top) (u.second.first.weak.mp Seq.top) (equiv z v)
  have c := singleRead f r h d.second.second singleAnswer
  have e := threeRead f g r ((Seq.mp.liftTree arrowTest).mp h)
    (u.second.second.first.weak.mp Seq.top) (u.second.second.second.weak.mp Seq.top)
    (equiv z (arrow x y))
  have n := threeRead f g r ((Seq.mp.liftTree allTest).mp h)
    (u.first.weak.mp Seq.top) (u.second.second.second.weak.mp Seq.top) (equiv z w)
  exact (together a (together b (together c (together e n)))).intro.intro.proof

private def table := conj (TruthBound.typed 3 8) (all 210 (imp (maps 210 6 3) rows))

private def comparison : Rule given (reads table) := by
  have h : Seq [given] given := Seq.top
  have g := h.first.first.first
  have d := h.second.first
  have p := Seq.pair d.first d.second.first
  have a : Seq [maps 210 6 3,given] (here 210) :=
    ((((Seq.mp.liftTree (((mapSmall.inst 210 (by decide)).inst 6 (by decide)).inst 3 (by decide)).proof).mp g.weak).mp p.weak).mp Seq.top)
  have e : Seq [here 210,given] (reads (maps 210 6 3)) :=
    ((((Seq.mp.liftTree (((mapRead.inst 210 (by decide)).inst 6 (by decide)).inst 3 (by decide)).proof).mp g.weak).mp Seq.top).mp p.weak)
  have b := ((Seq.mp.liftTree tested).mp h).weak.mp a
  have u := bounded 210 (fresh (by decide +kernel)) a e b
  exact (together ((Seq.mp.liftTree typed).mp h) u).intro.proof

def sourceRead : Rule model (imp (objects 3) (imp (here 8) (reads sat₀))) := by
  let Γ := [here 8,objects 3,model]
  have h : Seq Γ given := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have a := (Seq.mp.liftTree comparison).mp h
  have b : Seq Γ (reads sat₀) :=
    (Seq.mp.liftTree (Canonical.verified (reads table) (reads sat₀)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))).mp a
  exact b.intro.intro.intro.proof

def targetRead : Rule model (imp (objects 4) (imp (here 9) (reads sat₁))) := by
  have h : Seq [] (imp model (imp (objects 4) (imp (here 9) (reads sat₁)))) :=
    ((Seq.mp.liftTree (.generalize 3 (.generalize 8 sourceRead))).inst 4
      (by decide +kernel)).inst 9 (by decide +kernel)
  exact h.proof

end LTF.UG2.Absolute
