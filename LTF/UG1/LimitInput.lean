import LTF.UG1.LimitParts

namespace LTF.UG1.Limit
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed limits)
open EntryCanon (query)
set_option maxRecDepth 8192

def elementary := ((OpenB.elementary.change 3 84).change 4 85).change 5 86

def actual : Rule seed elementary := by
  have h : Seq [seed] seed := Seq.top
  have t : Seq [seed] elementary :=
    fastRename h.second.second.first (by decide +kernel)
  exact t.intro.proof

private def members := CriticalMove.members.change 5 86
private def given := ((CriticalMove.given.change 1 82).change 5 86).change 9 89
private def point := ((CriticalMove.result.change 1 82).change 5 86).change 9 89

private def atomic : Rule elementary members := by
  have d := Tree.generalize 3 (Tree.generalize 4 (Tree.generalize 5 MemberTest.members))
  have t : Seq [] (imp elementary members) :=
    (((Seq.mp.liftTree d).inst 84 (by decide +kernel)).inst 85
      (by decide +kernel)).inst 86 (by decide +kernel)
  exact t.proof

private def movement : Rule seed (conj first fixes) := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first.second.second.second.first
  have f : Seq [seed] fixes := fastRename c.second.second.second (by decide +kernel)
  have n : Seq [seed] (neg (query 86 89 89)) := fastRename c.second.second.first (by decide +kernel)
  have l : Seq [seed] (CriticalMove.linear.change 1 82) :=
    fastRename h.second.first.first.first.second.second (by decide +kernel)
  have g : Seq [seed] given := Seq.pair c.first (Seq.pair n (Seq.pair f l))
  have m := (Seq.mp.liftTree (U1.cut actual atomic)).mp h
  have d := Tree.generalize 1 (Tree.generalize 5 (Tree.generalize 9 CriticalMove.up))
  have t : Seq [seed] (imp given (imp members point)) :=
    (((Seq.mp.liftTree d).inst 82 (by decide +kernel)).inst 86 (by decide +kernel)).inst 89 (by decide +kernel)
  have a : Seq [seed] first := fastRename ((t.mp g).mp m) (by decide +kernel)
  exact (Seq.pair a f).intro.proof

private def laws := ((((ChainTail.laws.change 0 81).change 1 82).change 5 86).change
  6 93).change 7 87
private def iteration := all 30 (imp (mem 30 81) (ex 32 (ex 33 (ex 34
  (conj (succAt 30 32) (conj (query 87 30 33)
    (conj (query 87 32 34) (query 86 33 34))))))))

private def steps : Rule seed laws := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first
  have u : Seq [seed] (Coordinate.total 87 93) := fastRename c.first.first.second (by decide +kernel)
  have t : Seq [seed] ((ChainTail.single.change 7 87).change 6 93) :=
    fastRename u (by decide +kernel)
  have r : Seq [seed] ranged := fastRename c.first.second (by decide +kernel)
  have i : Seq [seed] iteration := fastRename c.second.second.second.second (by decide +kernel)
  have l : Seq [seed] laws := Seq.pair h.first.second.second.second.first
    (Seq.pair t (Seq.pair r i))
  exact l.intro.proof

private def predecessor : Rule seed pred := by
  have h : Seq [seed] seed := Seq.top
  have u : Seq [seed] (Statement.inductiveAtZero.change 0 81) :=
    fastRename h.first.second.second.second.second (by decide +kernel)
  have n : Seq [seed] (imp (Statement.inductiveAtZero.change 0 81) (transitive 81)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 81 (by decide +kernel)
  have d := Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 5
    (Tree.generalize 6 (Tree.generalize 7 Predecessor.derive))))
  have f : Seq [seed] (imp (transitive 81) (imp laws pred)) :=
    (((((Seq.mp.liftTree d).inst 81 (by decide +kernel)).inst 82 (by decide +kernel)).inst 86
      (by decide +kernel)).inst 93 (by decide +kernel)).inst 87 (by decide +kernel)
  exact ((f.mp (n.mp u)).mp ((Seq.mp.liftTree steps).mp h)).intro.proof

def prepare : Rule seed input := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first
  have t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have d : Seq [seed] (iff (query 87 88 89) (Descent.edge 87 88 89)) :=
    (((Seq.mp.liftTree t).inst 87 (by decide +kernel)).inst 88 (by decide +kernel)).inst 89 (by decide +kernel)
  have i : Seq [seed] initial := Seq.pair c.second.first (d.second.mp c.second.second.first)
  have v : Seq [seed] (imp (Coordinate.total 87 93) single) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 87 (by decide +kernel)).inst 93 (by decide +kernel)
  have u : Seq [seed] (Coordinate.total 87 93) := fastRename c.first.first.second (by decide +kernel)
  have r : Seq [seed] ranged := fastRename c.first.second (by decide +kernel)
  have m := (Seq.mp.liftTree movement).mp h
  have p := (Seq.mp.liftTree predecessor).mp h
  exact (Seq.pair m (Seq.pair (Seq.pair i (v.mp u)) (Seq.pair p r))).intro.proof

end LTF.UG1.Limit
