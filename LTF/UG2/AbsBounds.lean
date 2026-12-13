import LTF.UG2.AbsNatural
import LTF.UG2.AbsGraph
import LTF.UG2.CodeClosure
import LTF.UG2.TruthBound
import LTF.UG2.Canonical

/-! All assignments and both truth relations must fit in the ambient
rank. Syntax uses the original domain as a set closed under pairing.
Its arity remains the internally quantified natural in slot 6. -/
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
open Height (D)
open Geometry (layered)
open Natural (natAt tests)
open AtomicClause (lang sat₀ sat₁)

def rankData := TruthBound.stage.change 200 250
def structureAt := ex 201 rankData
def model := conj (room 250) (conj structureAt
  (conj (tests 250) (conj (Natural.closed D) (Stable.closed D))))
def raw := conj (room 250) (conj layered structureAt)

def enrich : Rule raw model := by
  have h : Seq [raw] raw := Seq.top
  have r := h.first.first
  have l := h.second.first
  have t := (((Seq.mp.liftTree Natural.includesRank).mp r).mp h.first.second.second).mp
    ((Seq.mp.liftTree Natural.inDomain).mp l)
  have a := ((Seq.mp.liftTree Natural.derive).mp r).mp t
  exact (Seq.pair h.first (Seq.pair h.second.second (Seq.pair a
    (Seq.pair ((Seq.mp.liftTree Natural.source).mp l)
      ((Seq.mp.liftTree Stable.domain).mp l))))).intro.proof

def admits : Rule model (imp (natAt 6) (here 6)) := by
  have h : Seq [model] model := Seq.top
  have u : Seq [model] (imp (natAt 6) (here 6)) := h.second.second.first.first.inst 6 (by decide)
  exact u.intro.proof

private def pairsIn : Rule (Stable.closed D) (CodeClosure.paired.change 8 D) := by
  let Γ := [op 62 60 61,conj (mem 60 D) (mem 61 D),Stable.closed D]
  have h : Seq Γ (Stable.closed D) := Seq.top.weak.weak
  have u : Seq Γ (imp (op 62 60 61) (imp (conj (mem 60 D) (mem 61 D))
      (imp (Stable.closed D) (mem 62 D)))) :=
    (((((Seq.mp.liftTree (.generalize 250 pairOut.proof)).inst D (by decide)).inst 62 (by decide)).inst 60 (by decide)).inst 61 (by decide))
  have m := ((u.mp Seq.top).mp Seq.top.weak).mp h
  exact (Seq.gen 60 (Seq.gen 61 (Seq.gen 62 m.intro.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))).intro.proof

def languageBound : Rule model (imp (natAt 6) (imp lang (here 7))) := by
  let Γ := [lang,natAt 6,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have d := h.second.second.second
  have n : Seq Γ (CodeClosure.naturals.change 8 D) := Alpha.convert d.first (by decide +kernel)
  have p := (Seq.mp.liftTree pairsIn).mp d.second
  have u : Seq Γ (imp (CodeClosure.input.change 8 D) (CodeClosure.contains.change 8 D)) :=
    (Seq.mp.liftTree (.generalize 8 CodeClosure.bounded)).inst D (by decide +kernel)
  have k := u.mp (Seq.pair n (Seq.pair p (Seq.pair Seq.top.weak Seq.top)))
  have v := ((h.first.first.first.second.second.inst D (by decide)).mp
    h.first.second.second).inst 7 (by decide)
  exact (v.mp (Alpha.convert k (by decide))).intro.intro.intro.proof

def objects (v : Nat) := conj (here 6) (bothHere v 7)
private def allTyped : Rule model (imp (objects 3) (all 47
    (imp (TruthBound.typed 3 47) (here 47)))) := by
  let Γ := [rankData,objects 3,model]
  have h : Seq [objects 3,model] model := Seq.top.weak
  have d : Seq Γ (imp rankData (imp (objects 3)
      (all 47 (imp (TruthBound.typed 3 47) (here 47))))) :=
    (Seq.mp.liftTree (.generalize 200 TruthBound.allTables)).inst 250 (by decide +kernel)
  have a := (d.mp Seq.top).mp Seq.top.weak
  exact (Seq.obtainEx h.second.first a (fresh (by decide +kernel))
    (by decide +kernel)).intro.intro.proof

def leftBound : Rule model (imp (objects 3) (imp sat₀ (here 8))) := by
  let Γ := [sat₀,objects 3,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have s : Seq Γ sat₀ := Seq.top
  have t : Seq Γ (TruthBound.typed 3 8) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp s.first
  have u := (((Seq.mp.liftTree allTyped).mp h).mp Seq.top.weak).inst 8 (by decide)
  exact (u.mp t).intro.intro.intro.proof

def rightBound : Rule model (imp (objects 4) (imp sat₁ (here 9))) := by
  let Γ := [sat₁,objects 4,model]
  have h : Seq Γ model := Seq.top.weak.weak
  have s : Seq Γ sat₁ := Seq.top
  have t : Seq Γ (TruthBound.typed 4 9) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide +kernel))).mp s.first
  have f : Seq Γ (imp model (imp (objects 4) (all 47
      (imp (TruthBound.typed 4 47) (here 47))))) :=
    (Seq.mp.liftTree (.generalize 3 allTyped)).inst 4 (by decide +kernel)
  have u := ((f.mp h).mp Seq.top.weak).inst 9 (by decide)
  exact (u.mp t).intro.intro.intro.proof

end LTF.UG2.Absolute
