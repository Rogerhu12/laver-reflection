import LTF.UG3.Eligible

/-! The two different inclusions needed for a lifted graph. The lower
    one uses gamma < i. The upper one uses theta ≤ eta < lambda, so
    equality at eta does not require a separate rank uniqueness axiom. -/
namespace LTF.UG3.Narrow
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Height (D V i K)
open Interpolation (opened)
open Square (rankData)
set_option maxRecDepth 8192

def sub (v w : Nat) := all 15 (imp (mem 15 v) (mem 15 w))
def rank (i v : Fin 140) := OpenB.read (B.EmbeddingFormula.rankStage i v)
def level (i v : Fin 140) := conj (OpenB.read (B.EmbeddingFormula.limit i)) (rank i v)

private def inclusion : Rule (level 27 30)
    (all 128 (all 121 (imp (layer 128 121) (sub 121 D)))) := by
  have b : Rule (level 27 30) rankData := Alpha.sound 96 _ _ (by decide)
  have e : Seq [] (imp rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  let Γ := [layer 128 121,level 27 30]
  have h : Seq Γ rankData := (Seq.mp.liftTree b).mp Seq.top.weak
  have m := (((Seq.mp.liftTree Square.innerLevels).mp h).spec.spec.mp Seq.top).first
  have a : Seq Γ (imp (mem 121 D) (all 41 (imp (mem 41 121) (mem 41 D)))) :=
    ((Seq.mp.liftTree e.proof).mp h).inst 121 (by decide)
  have u : Seq Γ (sub 121 D) := Alpha.convert (a.mp m) (by decide)
  exact (Seq.gen 128 (Seq.gen 121 u.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def nesting := Tree.generalize 27 (Tree.generalize D inclusion)

def lower : Rule layered (imp (mem 27 i) (imp (level 35 40) (sub D V))) := by
  let Γ := [level 35 40,mem 27 i,layered]
  have a : Seq Γ layered := Seq.top.weak.weak
  let p := OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30)
  have v : Seq Γ p := a.second.second.first
  have b : Seq Γ (rank 27 30) :=
    (Seq.mp.liftTree (Alpha.sound 96 p (rank 27 30) (by decide))).mp v
  have s : Seq Γ (imp (level 35 40) (all 128 (all 121 (imp
      (conj (mem 128 i) (rank 128 121)) (sub 121 V))))) :=
    ((Seq.mp.liftTree nesting).inst i (by decide)).inst V (by decide)
  have t : Seq Γ (imp (conj (mem 27 i) (rank 27 30)) (sub D V)) :=
    ((s.mp Seq.top).inst 27 (by decide)).inst D (by decide)
  exact (t.mp (Seq.pair Seq.top.weak b)).intro.intro.intro.proof

private def etaBelow : Rule seed (mem 90 82) := by
  have h : Seq [seed] seed := Seq.top
  have t := h.second.second.second
  have r : Seq [seed] (all 60 (all 61 (imp (EntryCanon.query 87 60 61) (mem 61 82)))) :=
    Alpha.convert t.first.first.second (by decide)
  have u : Seq [seed] (imp (EntryCanon.query 87 81 90) (mem 90 82)) :=
    (r.inst 81 (by decide)).inst 90 (by decide)
  have e : Seq [seed] (iff (EntryCanon.query 87 81 90) (edge 87 81 90)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 87 (by decide)).inst 81 (by decide)).inst 90 (by decide)
  exact (u.mp (e.second.mp t.second.second.second.first)).intro.proof

private def belowLambda : Rule seed (imp (le 1 90) (mem 1 82)) := by
  let Γ := [neg (mem 1 82),le 1 90,seed]
  have h : Seq Γ seed := Seq.top.weak.weak
  have m := (Seq.mp.liftTree etaBelow).mp h
  have tr : Seq Γ (Endpoint.trans 82) := Alpha.convert h.second.first.first.first.first (by decide)
  have a : Seq Γ (imp (mem 90 82) (all 41 (imp (mem 41 90) (mem 41 82)))) :=
    tr.inst 90 (by decide)
  have b : Seq Γ (imp (mem 1 90) (mem 1 82)) := (a.mp m).inst 1 (by decide)
  have x : Seq Γ (le 1 90) := Seq.top.weak
  have n : Seq Γ (neg (mem 1 82)) := Seq.top
  have z := x.mp (Seq.deny (b.weak.mp Seq.top) n.weak)
  have w : Seq Γ (neg (mem 90 82)) := eqMove z n rfl
  exact (Seq.raa m w).intro.intro.proof

private def large : Rule seed (level 82 84) := by
  let p := conj (OpenB.read (B.EmbeddingFormula.limit (82 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84))
  have h : Seq [seed] seed := Seq.top
  have t := h.second.first
  have r : Seq [seed] p := Seq.pair t.first t.second.second.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 96 p (level 82 84) (by decide))).mp r).intro.proof

def upper : Rule opened (sub 107 84) := by
  have h : Seq [opened] opened := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp h.first
  have a : Seq [opened] seed := c.first.first.first.first.first
  have v := h.second.second.first.second.second.second.first.first
  have b := ((Seq.mp.liftTree belowLambda).mp a).mp v.first
  have s : Seq [opened] (imp (level 82 84) (all 128 (all 121 (imp
      (conj (mem 128 82) (rank 128 121)) (sub 121 84))))) :=
    ((Seq.mp.liftTree nesting).inst 82 (by decide)).inst 84 (by decide)
  have t : Seq [opened] (imp (conj (mem 1 82) (rank 1 107)) (sub 107 84)) :=
    (((s.mp ((Seq.mp.liftTree large).mp a)).inst 1 (by decide)).inst 107 (by decide))
  let p := OpenB.read (B.EmbeddingFormula.rankStage (1 : Fin 120) 107)
  have d : Seq [opened] (rank 1 107) :=
    (Seq.mp.liftTree (Alpha.sound 96 p (rank 1 107) (by decide))).mp v.second.second.first
  exact (t.mp (Seq.pair b d)).intro.proof

end LTF.UG3.Narrow
