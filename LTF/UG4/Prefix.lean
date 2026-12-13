import LTF.U1.Geometry

/-! Strict increase for arbitrary comparable indices on the copied chain. -/
namespace LTF.UG4.Prefix
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (seed powers carrierData prefixU)
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 8192

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def canon := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))

def nat (x : Nat) := Statement.inductiveAtZero.change 0 x

def law := conj (succAt 81 93) (conj ((ChainTail.single.change 6 93).change 7 87)
  (conj ((ChainTail.ranged.change 1 82).change 7 87)
    ((((ChainTail.iteration.change 0 81).change 5 86).change 7 87))))

def seqData : Rule seed law := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first
  have s : Seq [seed] ((ChainTail.single.change 6 93).change 7 87) :=
    Alpha.convert c.first.first.second (by decide)
  have r : Seq [seed] ((ChainTail.ranged.change 1 82).change 7 87) :=
    Alpha.convert c.first.second (by decide)
  have i : Seq [seed] (((ChainTail.iteration.change 0 81).change 5 86).change 7 87) :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide))).mp c.second.second.second.second
  exact (Seq.pair h.first.second.second.second.first (Seq.pair s (Seq.pair r i))).intro.proof

def natural : Rule seed (nat 81) := by
  have h : Seq [seed] seed := Seq.top
  have n : Seq [seed] (nat 81) := Alpha.convert h.first.second.second.second.second (by decide)
  exact n.intro.proof

def nat80 : Rule seed (nat 80) := by
  have h : Seq [seed] seed := Seq.top
  have n : Seq [seed] (imp Statement.inductiveAtZero (all 5 (imp (succAt 0 5) (nat 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 0 (by decide)
  have d : Seq [seed] (imp (succAt 0 80) (nat 80)) := (n.mp h.first.first).inst 80 (by decide)
  exact (d.mp h.first.second.first).intro.proof

def prior := all 24 (all 25 (imp (succAt 24 25) (imp (mem 25 93)
  (conj (mem 24 93) (all 26 (imp (query 87 25 26)
    (ex 27 (conj (query 87 24 27) (query 86 27 26)))))))))

def predRule : Rule seed prior := by
  have h : Seq [seed] seed := Seq.top
  have n := (Seq.mp.liftTree natural).mp h
  have tr : Seq [seed] (imp (nat 81) (transitive 81)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 81 (by decide)
  let t := Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 5 (Tree.generalize 6
    (Tree.generalize 7 Predecessor.derive))))
  have d : Seq [seed] (imp (transitive 81) (imp law prior)) :=
    (((((Seq.mp.liftTree t).inst 81 (by decide)).inst 82 (by decide)).inst 86
      (by decide)).inst 93 (by decide)).inst 87 (by decide)
  exact ((d.mp (tr.mp n)).mp ((Seq.mp.liftTree seqData).mp h)).intro.proof

def members := CriticalMove.members.change 5 86
def elem := OpenB.read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)
def renamed := ((OpenB.elementary.change 3 84).change 4 85).change 5 86
private def rebind : Rule elem renamed := Alpha.sound 128 _ _ (by decide +kernel)

def membership : Rule elem members := by
  let t := Tree.generalize 3 (Tree.generalize 4 (Tree.generalize 5 MemberTest.members))
  have d : Seq [] (imp renamed members) :=
    (((Seq.mp.liftTree t).inst 84 (by decide)).inst 85 (by decide)).inst 86 (by decide)
  exact cut rebind d.proof

def move := ((CriticalMove.given.change 1 82).change 5 86).change 9 89
def motion : Rule seed move := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first.second.second.second.first
  have n : Seq [seed] (neg (query 86 89 89)) := Alpha.convert c.second.second.first (by decide)
  have f : Seq [seed] (all 20 (imp (mem 20 89) (query 86 20 20))) :=
    Alpha.convert c.second.second.second (by decide)
  have l : Seq [seed] (CriticalMove.linear.change 1 82) :=
    Alpha.convert h.second.first.first.first.second.second (by decide)
  exact (Seq.pair c.first (Seq.pair n (Seq.pair f l))).intro.proof

def grows (i : Nat) := imp (mem i 93) (all 26 (imp (query 87 i 26)
  (all 28 (imp (mem 28 82) (imp (query 86 26 28) (mem 26 28))))))
def increases := all 0 (imp Statement.inductiveAtZero (grows 0))
def initial := conj (vacuous 88) (query 87 88 89)
def baseData := conj (nat 81) (conj law (conj initial (conj move members)))

private def growTree : Rule baseData increases := by
  let t := Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 5 (Tree.generalize 6
    (Tree.generalize 7 (Tree.generalize 8 (Tree.generalize 9 Growth.derive))))))
  have d : Seq [] (imp baseData increases) :=
    (((((((Seq.mp.liftTree t).inst 81 (by decide)).inst 82 (by decide)).inst 86
      (by decide)).inst 93 (by decide)).inst 87 (by decide)).inst 88 (by decide)).inst 89 (by decide)
  exact d.proof

def grow : Rule seed increases := by
  have h : Seq [seed] seed := Seq.top
  have c := h.second.second.second.first
  have q : Seq [seed] (iff (query 87 88 89) (edge 87 88 89)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 88 (by decide)).inst 89 (by decide)
  have i := Seq.pair c.second.first (q.second.mp c.second.second.first)
  have a := (Seq.mp.liftTree natural).mp h
  have b := (Seq.mp.liftTree seqData).mp h
  have m := (Seq.mp.liftTree membership).mp h.second.second.first
  have k := (Seq.mp.liftTree motion).mp h
  have d : Seq [seed] baseData := Seq.pair a (Seq.pair b (Seq.pair i (Seq.pair k m)))
  exact ((Seq.mp.liftTree growTree).mp d).intro.proof

def single := Coordinate.single 87 93
def unique : Rule seed single := by
  have h : Seq [seed] law := ⟨seqData⟩
  have t : Seq [seed] (Coordinate.total 87 93) := Alpha.convert h.second.first (by decide)
  have u : Seq [seed] (imp (Coordinate.total 87 93) single) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 87 (by decide)).inst 93 (by decide)
  exact (u.mp t).intro.proof

def down := all 35 (imp (mem 35 82) (transitive 35))
def ranged := (ChainTail.ranged.change 1 82).change 7 87
def hypotheses := conj prior (conj increases (conj single (conj ranged down)))
def earlier (i y : Nat) := all 24 (imp (mem 24 i)
  (all 25 (imp (query 87 24 25) (mem 25 y))))
def inv (i : Nat) := imp (mem i 93) (all 35 (imp (query 87 i 35) (earlier i 35)))
def L := [query 87 24 25,mem 24 5,query 87 5 35,mem 5 93,succAt 4 5,inv 4,nat 4,hypotheses]
def pair := conj (query 87 4 27) (query 86 27 35)

private def old : Seq L (conj (mem 4 93) (ex 27 pair)) := by
  have h : Seq L hypotheses := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have p : Seq L (imp (succAt 4 5) (imp (mem 5 93)
      (conj (mem 4 93) (all 26 (imp (query 87 5 26)
        (ex 27 (conj (query 87 4 27) (query 86 27 26)))))))) :=
    (h.first.inst 4 (by decide)).inst 5 (by decide)
  have m := (p.mp Seq.top.weak.weak.weak.weak).mp Seq.top.weak.weak.weak
  have t : Seq L (imp (query 87 5 35) (ex 27 pair)) := m.second.inst 35 (by decide)
  exact Seq.pair m.first (t.mp Seq.top.weak.weak)

private def comparePoint : Seq (pair::L) (mem 25 35) := by
  have h : Seq L hypotheses := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have i : Seq L (inv 4) := Seq.top.weak.weak.weak.weak.weak
  have s : Seq L (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have q : Seq L (query 87 24 25) := Seq.top
  have p : Seq (pair::L) pair := Seq.top
  have n : Seq L (imp (nat 4) (grows 4)) := h.second.first.inst 4 (by decide)
  have a := (n.mp Seq.top.weak.weak.weak.weak.weak.weak).mp old.first
  have b : Seq L (imp (query 87 4 27) (all 28 (imp (mem 28 82)
      (imp (query 86 27 28) (mem 27 28))))) := a.inst 27 (by decide)
  have c : Seq (pair::L) (imp (mem 35 82) (imp (query 86 27 35) (mem 27 35))) :=
    (b.weak.mp p.first).inst 35 (by decide)
  have r := h.second.second.second
  have k : Seq L (imp (query 87 5 35) (mem 35 82)) :=
    (r.first.inst 5 (by decide)).inst 35 (by decide)
  have v := k.mp Seq.top.weak.weak
  have u := (c.mp v.weak).mp p.second
  have t : Seq (pair::L) (imp (mem 27 35) (all 2 (imp (mem 2 27) (mem 2 35)))) :=
    (r.second.spec.mp v).weak.inst 27 (by decide)
  have m : Seq (pair::L) (imp (mem 25 27) (mem 25 35)) := (t.mp u).inst 25 (by decide)
  have j : Seq L (imp (query 87 4 27) (earlier 4 27)) := (i.mp old.first).inst 27 (by decide)
  have d : Seq (mem 24 4::pair::L) (mem 25 35) :=
    m.weak.mp ((((j.weak.mp p.first).spec.weak.mp Seq.top).spec).mp q.weak.weak)
  have f : Seq (neg (mem 25 35)::pair::L) (neg (mem 24 4)) :=
    Seq.deny (d.intro.weak.weak.mp Seq.top) Seq.top.weak
  have e : Seq L (iff (mem 24 5) (imp (neg (mem 24 4)) (eq 24 4))) := s.inst 24 (by decide)
  have z := (e.first.mp Seq.top.weak).weak.weak.mp f
  have g : Seq (neg (mem 25 35)::pair::L) (query 87 4 25) := eqMove z q.weak.weak (by decide)
  have y : Seq L (imp (mem 4 93) (Coordinate.singleAt 87 4)) :=
    h.second.second.first.inst 4 (by decide)
  have w : Seq L (imp (query 87 4 27) (imp (query 87 4 25) (eq 27 25))) :=
    ((y.mp old.first).inst 27 (by decide)).inst 25 (by decide)
  have l := (w.weak.weak.mp p.first.weak).mp g
  exact Seq.raa (eqMove l u.weak (by decide) : Seq (neg (mem 25 35)::pair::L) (mem 25 35)) Seq.top

def strict : Rule hypotheses (Induction.result (inv 0)) := by
  have z : Seq [hypotheses] (Induction.base (inv 0)) := by
    change Seq [hypotheses] (all 4 (imp (vacuous 4) (inv 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.gen 35 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 24 _ (fresh (by decide))
    apply Seq.intro
    have e : Seq [vacuous 4,hypotheses] (vacuous 4) := Seq.top
    have n : Seq [vacuous 4,hypotheses] (neg (mem 24 4)) := e.inst 24 (by decide)
    exact Seq.boom Seq.top n.weak.weak.weak
  have v : Seq L (mem 25 35) := Seq.obtainEx old.second comparePoint (fresh (by decide)) (by decide)
  have d := Seq.gen 25 v.intro (fresh (by decide))
  have e := Seq.gen 24 d.intro (fresh (by decide))
  have f := Seq.gen 35 e.intro (fresh (by decide))
  have g := Seq.gen 5 f.intro.intro (fresh (by decide))
  have k : Seq [hypotheses] (Induction.onNaturals (inv 0)) :=
    Seq.gen 4 g.intro.intro (fresh (by decide))
  have a := Induction.guardedProof (inv 0) ⟨by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree a).mp z).mp k).intro.proof

def strict80 : Rule seed (inv 80) := by
  have h : Seq [seed] seed := Seq.top
  have l : Seq [seed] law := ⟨seqData⟩
  have o : Seq [seed] down := Alpha.convert h.second.first.first.first.second.first (by decide)
  have a : Seq [seed] hypotheses := Seq.pair ⟨predRule⟩ (Seq.pair ⟨grow⟩
    (Seq.pair ⟨unique⟩ (Seq.pair l.second.second.first o)))
  have b : Seq [seed] (imp (nat 80) (inv 80)) :=
    ((Seq.mp.liftTree strict).mp a).inst 80 (by decide)
  exact (b.mp ((Seq.mp.liftTree nat80).mp h)).intro.proof

def sub : Rule seed (all 24 (imp (mem 24 80) (mem 24 93))) := by
  have h : Seq [seed] seed := Seq.top
  have x : Seq [seed] (iff (mem 24 81) (imp (neg (mem 24 80)) (eq 24 80))) :=
    h.first.second.second.first.inst 24 (by decide)
  have y : Seq [seed] (iff (mem 24 93) (imp (neg (mem 24 81)) (eq 24 81))) :=
    h.first.second.second.second.first.inst 24 (by decide)
  have d : Seq [mem 24 80,seed] (mem 24 81) :=
    x.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))
  have u := y.second.weak.mp (Seq.intro (Seq.boom d.weak Seq.top))
  exact (Seq.gen 24 u.intro (fresh (by decide +kernel))).intro.proof

def bound : Rule seed (earlier 80 27) := by
  have h : Seq [seed] seed := Seq.top
  have x : Seq [seed] (iff (mem 80 81) (imp (neg (mem 80 80)) (eq 80 80))) :=
    h.first.second.second.first.inst 80 (by decide)
  have y : Seq [seed] (iff (mem 80 93) (imp (neg (mem 80 81)) (eq 80 81))) :=
    h.first.second.second.second.first.inst 80 (by decide)
  have i := x.second.mp (Seq.intro (Seq.ax (.refl 80)))
  have j := y.second.mp (Seq.intro (Seq.boom i.weak Seq.top))
  have q : Seq [seed] (iff (query 87 80 27) (edge 87 80 27)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 80 (by decide)).inst 27 (by decide)
  have m : Seq [seed] (imp (query 87 80 27) (earlier 80 27)) :=
    (((Seq.mp.liftTree strict80).mp h).mp j).inst 27 (by decide)
  exact (m.mp (q.second.mp h.second.second.second.second.second.first)).intro.proof

def extracted : Rule powers seed := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  exact c.first.first.first.first.first.intro.proof

def short : Rule (conj prefixU (earlier 80 27)) Right.below := by
  let p := conj prefixU (earlier 80 27)
  have h : Seq [p] p := Seq.top
  have a : Seq [p] (iff (edge Right.U 24 25) (conj (mem 24 80) (edge 87 24 25))) :=
    (h.first.inst 24 (by decide)).inst 25 (by decide)
  have q : Seq [p] (iff (query 87 24 25) (edge 87 24 25)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide)).inst 24 (by decide)).inst 25 (by decide)
  have i : Seq [edge Right.U 24 25,p] (conj (mem 24 80) (edge 87 24 25)) :=
    a.first.weak.mp Seq.top
  have l := (h.second.spec.weak.mp i.first).spec.mp (q.second.weak.mp i.second)
  have t := Seq.gen 24 (Seq.gen 25 l.intro (fresh (by decide))) (fresh (by decide))
  have z : Seq [p] Right.below := Alpha.convert t (by decide)
  exact z.intro.proof

end LTF.UG4.Prefix

namespace LTF.UG4
open LTF.C.Hilbert LTF.U1 LTF.U1.Geometry

def below : Rule powers Right.below := by
  have h : Seq [powers] powers := Seq.top
  have d := (Seq.mp.liftTree (cut Prefix.extracted Prefix.bound)).mp h
  exact ((Seq.mp.liftTree Prefix.short).mp (Seq.pair h.second.first d)).intro.proof

end LTF.UG4
