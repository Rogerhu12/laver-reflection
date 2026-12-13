import LTF.UG2.AbsGraph
import LTF.UG2.CodeLaws

/-! G14. Reading the operands of an atom and ranging over assignments
that agree away from one variable are absolute in a sufficiently
closed stage. Every assignment in the quantifier clause has the same
internal index set and the same bound on all its values. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open TupleAtom (atom)
open CodeLaws (matrix)
open AtomicClause (maps)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel together bounded)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def atomRead (r : Nat → Nat → Formula) (e : rel 250 (r 220 221) = r 220 221) :
    Rule region (imp (here 210) (imp (bothHere 50 51) (reads (atom r 210 50 51)))) := by
  let Γ := [bothHere 50 51,here 210,region]
  have h : Seq Γ region := Seq.top.weak.weak
  have t : Seq Γ (here 210) := Seq.top.weak
  have i : Seq Γ (bothHere 50 51) := Seq.top
  let p := conj (query 210 50 220) (conj (query 210 51 221) (r 220 221))
  have a : Seq (p::Γ) (bothHere 50 220) :=
    (((Seq.mp.liftTree (((queryIn.inst 210 (by decide)).inst 50 (by decide)).inst 220
      (by decide)).proof).mp h.weak).mp t.weak).mp Seq.top.first
  have b : Seq (p::Γ) (bothHere 51 221) :=
    (((Seq.mp.liftTree (((queryIn.inst 210 (by decide)).inst 51 (by decide)).inst 221
      (by decide)).proof).mp h.weak).mp t.weak).mp Seq.top.second.first
  let Δ := bothHere 220 221::Γ
  have z : Seq Δ (bothHere 220 221) := Seq.top
  have x : Seq Δ (reads (query 210 50 220)) :=
    (((Seq.mp.liftTree (((queryRead.inst 210 (by decide)).inst 50 (by decide)).inst 220
      (by decide)).proof).mp h.weak).mp t.weak).mp (Seq.pair i.first.weak z.first)
  have y : Seq Δ (reads (query 210 51 221)) :=
    (((Seq.mp.liftTree (((queryRead.inst 210 (by decide)).inst 51 (by decide)).inst 221
      (by decide)).proof).mp h.weak).mp t.weak).mp (Seq.pair i.second.weak z.second)
  have q : Seq Δ (reads (r 220 221)) := by
    unfold reads
    rw [e]
    exact Relativize.ident _
  have w : Seq Δ (reads p) := together x (together y q)
  exact (twoEx 220 221 (fresh (by decide)) (fresh (by decide)) (by decide)
    (Seq.pair a.second b.second) w).intro.intro.intro.proof

def valueEq : Rule region (imp (here 210) (imp (bothHere 50 51)
    (reads (atom eq 210 50 51)))) := atomRead eq rfl

def valueMem : Rule region (imp (here 210) (imp (bothHere 50 51)
    (reads (atom mem 210 50 51)))) := atomRead mem rfl

private def offRead : Rule region (imp (bothHere 210 211)
    (reads (Assignment.off 50 210 211))) := by
  let Γ := [bothHere 210 211,region]
  have h : Seq Γ region := Seq.top.weak
  have s : Seq Γ (bothHere 210 211) := Seq.top
  let p := conj (neg (eq 200 50)) (query 210 200 201)
  have d : Seq (p::Γ) (bothHere 200 201) :=
    (((Seq.mp.liftTree (((queryIn.inst 210 (by decide)).inst 200 (by decide)).inst 201
      (by decide)).proof).mp h.weak).mp s.first.weak).mp Seq.top.second
  have a : Seq (bothHere 200 201::Γ) (reads (query 210 200 201)) :=
    (((Seq.mp.liftTree (((queryRead.inst 210 (by decide)).inst 200 (by decide)).inst 201
      (by decide)).proof).mp h.weak).mp s.first.weak).mp Seq.top
  have b : Seq (p::Γ) (reads (query 211 200 201)) :=
    (((Seq.mp.liftTree (((queryRead.inst 211 (by decide)).inst 200 (by decide)).inst 201
      (by decide)).proof).mp h.weak).mp s.second.weak).mp d
  have e : Seq (bothHere 200 201::Γ) (reads p) :=
    together (Relativize.ident (neg (eq 200 50))) a
  exact (twoAll 200 201 (fresh (by decide)) (fresh (by decide)) (by decide) d e b).intro.intro.proof

def allValue : Rule region (imp (bothHere 6 3) (imp (bothHere 8 210) (imp (bothHere 50 51)
    (reads (matrix 50 210 211 3 (query 8 51 211)))))) := by
  let Γ := [bothHere 50 51,bothHere 8 210,bothHere 6 3,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak
  have v : Seq Γ (bothHere 6 3) := Seq.top.weak.weak
  have s : Seq Γ (bothHere 8 210) := Seq.top.weak
  have i : Seq Γ (bothHere 50 51) := Seq.top
  let p := conj (maps 211 6 3) (Assignment.off 50 210 211)
  have d : Seq (p::Γ) (here 211) :=
    (((Seq.mp.liftTree (((mapSmall.inst 211 (by decide)).inst 6 (by decide)).inst 3
      (by decide)).proof).mp h.weak).mp v.weak).mp Seq.top.first
  have m : Seq (here 211::Γ) (reads (maps 211 6 3)) :=
    (((Seq.mp.liftTree (((mapRead.inst 211 (by decide)).inst 6 (by decide)).inst 3
      (by decide)).proof).mp h.weak).mp Seq.top).mp v.weak
  have e : Seq (here 211::Γ) (reads p) :=
    together m (((Seq.mp.liftTree offRead).mp h.weak).mp (Seq.pair s.second.weak Seq.top))
  have a : Seq (p::Γ) (reads (query 8 51 211)) :=
    (((Seq.mp.liftTree (((queryRead.inst 8 (by decide)).inst 51 (by decide)).inst 211
      (by decide)).proof).mp h.weak).mp s.first.weak).mp (Seq.pair i.second.weak d)
  exact (bounded 211 (fresh (by decide)) d e a).intro.intro.intro.intro.proof

end LTF.UG2.Absolute
