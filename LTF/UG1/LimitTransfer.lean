import LTF.UG1.LimitEvaluation
import LTF.UG1.LimitInput

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

open AtomicClause (maps)

open AtomicClause (bundle comparison)
open Coordinate (graphs inDomain)

private def data := conj (Endpoint.trans 3) (conj (Endpoint.trans 4) OpenB.elementary)
private def basis := conj (Endpoint.trans 3) (conj (Endpoint.trans 4) (conj (maps 5 3 4)
  (conj graphs inDomain)))
private def result := conj (imp (full 31) (full 41)) (imp (extend 42 41) (extend 32 31))

private def domain : Rule data (imp graphs basis) := by
  let Δ := [graphs,data]
  have h : Seq Δ data := Seq.top.weak
  have g : Seq Δ graphs := Seq.top
  have m : Seq Δ (maps 5 3 4) := fastRename h.second.second.first (by decide +kernel)
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have r : Seq Δ (all 31 (all 32 (imp (maps 5 3 4)
      (imp (query 5 31 32) (mem 31 3))))) :=
    (((Seq.mp.liftTree t).inst 5 (by decide +kernel)).inst 3 (by decide +kernel)).inst 4 (by decide +kernel)
  have v : Seq Δ (all 51 (all 52 (imp (maps 5 3 4)
      (imp (query 5 51 52) (mem 51 3))))) := fastRename r (by decide +kernel)
  have a : Seq Δ (imp (maps 5 3 4) (imp (query 5 31 41) (mem 31 3))) :=
    r.spec.inst 41 (by decide +kernel)
  have b : Seq Δ (imp (maps 5 3 4) (imp (query 5 32 42) (mem 32 3))) :=
    (v.inst 32 (by decide +kernel)).inst 42 (by decide +kernel)
  have d := Seq.pair ((a.mp m).mp g.first) ((b.mp m).mp g.second)
  exact (Seq.pair h.first (Seq.pair h.second.first (Seq.pair m (Seq.pair g d)))).intro.intro.proof

private def assign (s : Tree supplies) : Rule slots
    (imp inDomain (ex 10 (two 3 10 31 32))) := by
  let Δ := [inDomain,slots]
  have a := Tree.generalize 50 (Tree.generalize 51 (Tree.generalize 52 (Tree.generalize 53 s)))
  have k : Seq Δ (imp slots (imp (vals 3 31 32 31) (ex 54 (tuple 3 54 31 32 31)))) :=
    ((((Seq.mp.liftTree a).inst 3 (by decide +kernel)).inst 31 (by decide +kernel)).inst 32
      (by decide +kernel)).inst 31 (by decide +kernel)
  have d : Seq Δ inDomain := Seq.top
  have r := (k.mp Seq.top.weak).mp (Seq.pair d.first (Seq.pair d.second d.first))
  have t : Seq Δ (ex 10 (tuple 3 10 31 32 31)) := fastRename r (by decide +kernel)
  have w : Seq Δ (ex 10 (two 3 10 31 32)) := by
    apply Seq.obtainEx t _ (fresh (by decide +kernel)) (by decide +kernel)
    have m : Seq (tuple 3 10 31 32 31::Δ) (tuple 3 10 31 32 31) := Seq.top
    exact Seq.witness 10 (Seq.pair m.first (Seq.pair m.second.first m.second.second.first))
  exact w.intro.intro.proof

private def work := [compiled,comparison,two 3 10 31 32,slots,basis]
private def readings (s : Tree supplies) : Seq work result := by
  have c : Seq work compiled := Seq.top
  have p : Seq work comparison := Seq.top.weak
  have l : Seq work (two 3 10 31 32) := Seq.top.weak.weak
  have i : Seq work slots := Seq.top.weak.weak.weak
  have b : Seq work basis := Seq.top.weak.weak.weak.weak
  have u := b.second.second
  have idx := Seq.pair i.first i.second.first
  have f := (((((((Seq.mp.liftTree Coordinate.move).mp l.first.first.second).mp
    u.first.first.second).mp p.second.first).mp idx).mp u.second.second).mp l.second).mp
    u.second.first
  have w := (Seq.mp.liftTree compileRows).mp c
  have a : Seq work (imp (mem 68 7) (iff (query 8 68 10) (query 9 68 11))) :=
    p.second.second.inst 68 (by decide +kernel)
  have d : Seq work (imp (mem 69 7) (iff (query 8 69 10) (query 9 69 11))) :=
    p.second.second.inst 69 (by decide +kernel)
  have t := Tree.generalize 50 (Tree.generalize 49 (Tree.generalize 10
    (Tree.generalize 51 (Tree.generalize 52 (evaluate s)))))
  have m : Seq work (imp (conditions 3 8)
      (conj (imp (two 3 10 31 32) (iff (query 8 68 10) (extend 32 31)))
        (imp (one 3 10 31) (iff (query 8 69 10) (full 31))))) :=
    (((((Seq.mp.liftTree t).inst 3 (by decide +kernel)).inst 8 (by decide +kernel)).inst
      10 (by decide +kernel)).inst 31 (by decide +kernel)).inst 32 (by decide +kernel)
  have n : Seq work (imp (conditions 4 9)
      (conj (imp (two 4 11 41 42) (iff (query 9 68 11) (extend 42 41)))
        (imp (one 4 11 41) (iff (query 9 69 11) (full 41))))) :=
    (((((Seq.mp.liftTree t).inst 4 (by decide +kernel)).inst 9 (by decide +kernel)).inst
      11 (by decide +kernel)).inst 41 (by decide +kernel)).inst 42 (by decide +kernel)
  have x := m.mp (Seq.pair i (Seq.pair b.first w.second.first))
  have y := n.mp (Seq.pair i (Seq.pair b.second.first w.second.second))
  have x1 := (x.second.mp (Seq.pair l.first l.second.first)).second
  have y1 := (y.second.mp (Seq.pair p.first f.first)).first
  have x2 := (x.first.mp l).first
  have y2 := (y.first.mp (Seq.pair p.first f)).second
  have r1 := Seq.intro (y1.weak.mp ((d.mp w.first.second).first.weak.mp (x1.weak.mp Seq.top)))
  have r2 := Seq.intro (x2.weak.mp ((a.mp w.first.first).second.weak.mp (y2.weak.mp Seq.top)))
  exact Seq.pair r1 r2

private def inside (s : Tree supplies) :
    Seq [bundle,two 3 10 31 32,slots,basis] result := by
  let Δ := [bundle,two 3 10 31 32,slots,basis]
  have h : Seq Δ bundle := Seq.top
  have a : Seq Δ (two 3 10 31 32) := Seq.top.weak
  have i : Seq Δ slots := Seq.top.weak.weak
  have w := ((Seq.mp.liftTree Quantified.agree).mp h).spec.mp a.first
  have v := (Seq.mp.liftTree synthesis).mp (Seq.pair i ((Seq.mp.liftTree language).mp h))
  have z := Height.unpack names (readings s) (by decide +kernel)
  have g : Seq Δ (imp comparison (imp (Height.block names compiled) result)) :=
    (z.intro.intro).weak
  apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide +kernel)
  exact (g.weak.mp Seq.top).mp v.weak

private def record := conj (Statement.inductiveAtZero.change 0 6) slots
private def onRecord (s : Tree supplies) : Seq [record,basis,data] result := by
  let Δ := [record,basis,data]
  have r : Seq Δ record := Seq.top
  have b : Seq Δ basis := Seq.top.weak
  have d : Seq Δ data := Seq.top.weak.weak
  have f : Seq Δ AtomicClause.tested := d.second.second.second
  have n : Seq Δ AtomicClause.num := fastRename r.first (by decide +kernel)
  have v := f.spec.mp n
  have t := ((Seq.mp.liftTree (assign s)).mp r.second).mp b.second.second.second.second
  have a := Height.unpack [7,8,9] (inside s) (by decide +kernel)
  have z := Height.unpack [10] a.intro (by decide +kernel)
  exact ((((Seq.mp.liftTree z.intro.intro.intro.proof).mp b).mp r.second).mp t).mp v

private def localTest (s : Tree supplies) (j : Tree three) : Rule data (imp graphs result) := by
  let Δ := [graphs,data]
  have d : Seq Δ data := Seq.top.weak
  have b : Seq Δ basis := ((Seq.mp.liftTree domain).mp d).mp Seq.top
  have x := Height.unpack [20,21,23,6] (onRecord s) (by decide +kernel)
  have v := ((Seq.mp.liftTree x.intro.intro.intro.proof).mp d).mp b
  exact (v.mp (Seq.mp.liftTree j)).intro.intro.proof

private def compare (s : Tree supplies) (j : Tree three) : Rule data (transfer 5) := by
  have k : Seq [data] (imp graphs result) := (Seq.mp.liftTree (localTest s j)).mp Seq.top
  have t := Seq.gen 31 (Seq.gen 32 (Seq.gen 41 (Seq.gen 42 k (fresh (by decide +kernel)))
    (fresh (by decide +kernel))) (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have f : Seq [data] (forward 5) := by
    have w : Seq [data] (imp (conj (query 5 26 28) (query 5 26 28))
        (conj (imp (full 26) (full 28)) (imp (extend 28 28) (extend 26 26)))) :=
      (((t.inst 26 (by decide +kernel)).inst 26 (by decide +kernel)).inst 28 (by decide +kernel)).inst 28 (by decide +kernel)
    apply Seq.gen 26 _ (fresh (by decide +kernel))
    apply Seq.gen 28 _ (fresh (by decide +kernel))
    exact Seq.intro (w.weak.mp (Seq.pair Seq.top Seq.top)).first
  have b : Seq [data] (backward 5) := by
    have w : Seq [data] (imp (conj (query 5 26 28) (query 5 70 73))
        (conj (imp (full 26) (full 28)) (imp (extend 73 28) (extend 70 26)))) :=
      (((t.inst 26 (by decide +kernel)).inst 70 (by decide +kernel)).inst 28 (by decide +kernel)).inst 73 (by decide +kernel)
    apply Seq.gen 26 _ (fresh (by decide +kernel))
    apply Seq.gen 28 _ (fresh (by decide +kernel))
    apply Seq.gen 70 _ (fresh (by decide +kernel))
    apply Seq.gen 73 _ (fresh (by decide +kernel))
    exact Seq.intro (w.weak.mp Seq.top).second
  exact (Seq.pair f b).intro.proof

private def ranks (a b : Nat) :=
  ((conj OpenB.low OpenB.domainStage).change 1 a).change 3 b

def fromTruth (s : Tree supplies) (j : Tree three) : Rule seed (transfer 86) := by
  have h : Seq [seed] seed := Seq.top
  have r := h.second.first
  have t := Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain)
  have l : Seq [seed] (imp (ranks 82 84) (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree t).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)
  have u : Seq [seed] (imp (ranks 83 85) (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree t).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)
  have x := l.mp (fastRename (Seq.pair r.first r.second.second.second.second.first)
    (by decide +kernel))
  have y := u.mp (fastRename (Seq.pair r.second.first r.second.second.second.second.second)
    (by decide +kernel))
  have e := (Seq.mp.liftTree actual).mp h
  have k := Tree.generalize 3 (Tree.generalize 4 (Tree.generalize 5 (compare s j)))
  have v : Seq [seed] (imp (conj (Endpoint.trans 84) (conj (Endpoint.trans 85) elementary))
      (transfer 86)) :=
    (((Seq.mp.liftTree k).inst 84 (by decide +kernel)).inst 85
      (by decide +kernel)).inst 86 (by decide +kernel)
  exact (v.mp (Seq.pair x (Seq.pair y e))).intro.proof

end LTF.UG1.Limit
