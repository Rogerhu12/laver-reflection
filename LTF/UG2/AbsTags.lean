import LTF.UG2.AbsLabels
import LTF.UG2.CodeLaws

/-! Bounds and absolute truth of the unary and binary syntax constructors. -/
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
open CodeLaws (unary binary)
open SyntaxTags (label)

private def tag (p : Formula) := ex 15 (conj p (op 52 15 14))

private def mark (p : Formula) (d : Rule model (measure 15 p)) :
    Rule model (imp (here 14) (measure 52 (tag p))) := by
  let Γ := [here 14,model]
  have h : Seq Γ model := Seq.top.weak
  have t := (Seq.mp.liftTree d).mp h
  have a : Seq (tag p::Γ) (here 52) := by
    apply Seq.obtainEx Seq.top _ (fresh (by simp [tag,ex,occurs] <;> decide +kernel)) (by decide)
    have w : Seq (conj p (op 52 15 14)::tag p::Γ) (op 52 15 14) := Seq.top.second
    have m : Seq (conj p (op 52 15 14)::tag p::Γ) (here 15) := t.first.weak.weak.mp Seq.top.first
    exact ((((Seq.mp.liftTree (((pairOut.inst 52 (by decide)).inst 15 (by decide)).inst 14 (by decide)).proof).mp w).mp (Seq.pair m Seq.top.weak.weak)).mp h.first.first.first.weak.weak)
  have b : Seq (here 52::Γ) (reads (tag p)) := by
    have y : Seq (p::here 52::Γ) (here 15) := t.first.weak.weak.mp Seq.top
    have r : Seq (p::here 52::Γ) (reads (op 52 15 14)) :=
      ((((Seq.mp.liftTree (((pairRead.inst 52 (by decide)).inst 15 (by decide)).inst 14 (by decide)).proof).mp h.first.first.weak.weak).mp Seq.top.weak).mp (Seq.pair y Seq.top.weak.weak))
    exact boundedEx 15 (fresh (by decide +kernel)) y (t.second.weak.weak.mp Seq.top) r
  exact (Seq.pair a.intro b.intro).intro.intro.proof

def unaryTest : Rule model (imp (here 50) (measure 52 (unary 50 52))) := by
  have d : Seq [] (imp model (imp (here 50) (measure 52 (unary 50 52)))) :=
    (Seq.mp.liftTree (.generalize 14 (mark (label 2) label2))).inst 50 (by decide +kernel)
  exact d.proof

def stamped (k : Nat) := binary k 50 51 52
def measured (p : Formula) := imp (bothHere 50 51) (measure 52 p)

private def compound (k : Nat) (d : Rule model (measure 15 (label k))) :
    Rule model (measured (stamped k)) := by
  let Γ := [bothHere 50 51,model]
  have h : Seq Γ model := Seq.top.weak
  have m : Seq Γ (bothHere 50 51) := Seq.top
  have r := (Seq.mp.liftTree (mark _ d)).mp h
  have a : Seq (op 14 50 51::Γ) (here 14) :=
    ((((Seq.mp.liftTree (((pairOut.inst 14 (by decide)).inst 50 (by decide)).inst 51 (by decide)).proof).mp Seq.top).mp m.weak).mp h.first.first.first.weak)
  have x : Seq (stamped k::Γ) (here 52) := by
    apply Seq.obtainEx Seq.top _ (fresh (by simp [stamped,binary,ex,occurs] <;> decide +kernel)) (by decide)
    let v := conj (op 14 50 51) (tag (label k))
    have y : Seq (v::stamped k::Γ) v := Seq.top
    exact (r.weak.weak.mp (a.intro.weak.weak.mp y.first)).first.mp y.second
  have y : Seq (here 52::Γ) (reads (stamped k)) := by
    let Δ := here 52::Γ
    have w : Seq (op 14 50 51::Δ) (here 14) := a.intro.weak.weak.mp Seq.top
    have l : Seq (here 14::Δ) (reads (op 14 50 51)) :=
      ((((Seq.mp.liftTree (((pairRead.inst 14 (by decide)).inst 50 (by decide)).inst 51 (by decide)).proof).mp h.first.first.weak.weak).mp Seq.top).mp m.weak.weak)
    have u := (r.weak.weak.mp w).second.mp Seq.top.weak
    exact boundedEx 14 (fresh (by decide +kernel)) w l u
  exact (Seq.pair x.intro y.intro).intro.intro.proof

def eqTest := compound 0 label0
def memTest := compound 1 label1
def arrowTest := compound 3 label3
def allTest := compound 4 label4

def eitherTag := imp (neg (stamped 0)) (stamped 1)
def eitherTest : Rule model (measured eitherTag) := by
  let Γ := [bothHere 50 51,model]
  have h : Seq Γ model := Seq.top.weak
  have a := ((Seq.mp.liftTree eqTest).mp h).mp Seq.top
  have b := ((Seq.mp.liftTree memTest).mp h).mp Seq.top
  have n : Seq (neg (here 52)::eitherTag::Γ) (neg (stamped 0)) :=
    Seq.deny (a.first.weak.weak.weak.mp Seq.top) Seq.top.weak
  have d : Seq (eitherTag::Γ) (here 52) :=
    Seq.raa (b.first.weak.weak.mp (Seq.top.weak.mp n)) Seq.top
  have v : Seq (here 52::Γ) (reads eitherTag) :=
    arrow (negative (a.second.weak.mp Seq.top)) (b.second.weak.mp Seq.top)
  exact (Seq.pair d.intro v.intro).intro.intro.proof

end LTF.UG2.Absolute
