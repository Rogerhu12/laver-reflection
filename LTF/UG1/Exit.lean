import LTF.U1.Boundary
import LTF.C.FixedCut

/-! Escape on the full critical sequence. The induction keeps the domain
test for the sequence. The restricted graph is used only on points of
the proposed cut, which are ordinals in the rank level at gamma. -/
namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Exit

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

private def canonical := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

private def cutSingle := all 31 (imp (mem 31 93) (ex 37 (conj (query 87 31 37)
  (all 38 (imp (query 87 31 38) (eq 37 38))))))
private def ranged := all 30 (all 33 (imp (query 87 30 33) (mem 33 82)))
private def iteration := all 30 (imp (mem 30 81) (ex 32 (ex 33 (ex 34
  (conj (succAt 30 32) (conj (query 87 30 33)
    (conj (query 87 32 34) (query 86 33 34))))))))
private def laws := conj (succAt 81 93) (conj cutSingle (conj ranged iteration))
private def previous :=
  all 24 (all 25 (imp (succAt 24 25) (imp (mem 25 93)
    (conj (mem 24 93) (all 26 (imp (query 87 25 26)
      (ex 27 (conj (query 87 24 27) (query 86 27 26)))))))))

private def predecessor : Tree (imp (transitive 81) (imp laws previous)) := by
  have t := Tree.generalize 0 (Tree.generalize 1 (Tree.generalize 5
    (Tree.generalize 6 (Tree.generalize 7 Predecessor.derive))))
  have s : Seq [] (imp (transitive 81) (imp laws previous)) :=
    (((((Seq.mp.liftTree t).inst 81 (by decide)).inst 82 (by decide)).inst 86
      (by decide)).inst 93 (by decide)).inst 87 (by decide)
  exact s.proof

private def cutInitial := conj (vacuous 88) (query 87 88 89)
private def test (i : Nat) :=
  imp (mem i 93) (all 26 (imp (query 87 i 26) (mem 26 100)))
private def closedUnder :=
  all 102 (all 103 (imp (conj (mem 102 100) (query 86 102 103)) (mem 103 100)))
private def cutUnique := conj (query 87 4 37) (all 38 (imp (query 87 4 38) (eq 37 38)))

private def cutBase : Seq [mem 89 100,cutInitial,cutSingle] (Induction.base (test 0)) := by
  change Seq [mem 89 100,cutInitial,cutSingle] (all 4 (imp (vacuous 4) (test 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 26 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [query 87 4 26,mem 4 93,vacuous 4,mem 89 100,cutInitial,cutSingle]
  have i : Seq Γ cutInitial := Seq.top.weak.weak.weak.weak
  have f : Seq Γ cutSingle := Seq.top.weak.weak.weak.weak.weak
  have u : Seq Γ (imp (mem 4 93) (ex 37 cutUnique)) := f.inst 4 (by decide)
  have z : Seq Γ (imp (vacuous 88) (imp (vacuous 4) (eq 88 4))) :=
    (Seq.mp.liftTree (Tree.generalize 8 emptyUnique)).inst 88 (by decide)
  have x : Seq Γ (query 87 4 89) := eqMove ((z.mp i.first).mp Seq.top.weak.weak)
    i.second (by decide)
  apply Seq.obtainEx (u.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
  have p : Seq (cutUnique::Γ) cutUnique := Seq.top
  have a : Seq (cutUnique::Γ) (imp (query 87 4 89) (eq 37 89)) :=
    p.second.inst 89 (by decide)
  have b : Seq (cutUnique::Γ) (imp (query 87 4 26) (eq 37 26)) :=
    p.second.inst 26 (by decide)
  have e : Seq (cutUnique::Γ) (eq 89 26) := eqMove (a.mp x.weak) (b.mp Seq.top.weak) (by decide)
  have m : Seq Γ (mem 89 100) := Seq.top.weak.weak.weak
  exact eqMove e m.weak (by decide)

private def cutStep : Seq [closedUnder,previous] (Induction.step (test 0)) := by
  change Seq [closedUnder,previous] (all 4 (imp (test 4) (all 5 (imp (succAt 4 5) (test 5)))))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 26 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [query 87 5 26,mem 5 93,succAt 4 5,test 4,closedUnder,previous]
  let link := conj (query 87 4 27) (query 86 27 26)
  have p : Seq Γ previous := Seq.top.weak.weak.weak.weak.weak
  have h : Seq Γ (imp (succAt 4 5) (imp (mem 5 93)
      (conj (mem 4 93) (all 26 (imp (query 87 5 26) (ex 27 link)))))) :=
    (p.inst 4 (by decide)).inst 5 (by decide)
  have d := (h.mp Seq.top.weak.weak).mp Seq.top.weak
  have t : Seq Γ (test 4) := Seq.top.weak.weak.weak
  have v : Seq Γ (imp (query 87 4 27) (mem 27 100)) := (t.mp d.first).inst 27 (by decide)
  have k : Seq Γ closedUnder := Seq.top.weak.weak.weak.weak
  have c : Seq Γ (imp (conj (mem 27 100) (query 86 27 26)) (mem 26 100)) :=
    (k.inst 27 (by decide)).inst 26 (by decide)
  apply Seq.obtainEx (d.second.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
  have l : Seq (link::Γ) link := Seq.top
  exact c.weak.mp (Seq.pair (v.weak.mp l.first) l.second)

private def nat (i : Nat) := Statement.inductiveAtZero.change 0 i
private def path := conj cutInitial (conj cutSingle (conj previous
  (conj (nat 80) (conj (mem 80 93) (query 87 80 27)))))

private def run : Tree (imp path (imp (mem 89 100) (imp closedUnder (mem 27 100)))) := by
  let Γ := [closedUnder,mem 89 100,path]
  have h : Seq Γ path := Seq.top.weak.weak
  have a := (((Seq.mp.liftTree cutBase.intro.intro.intro.proof).mp h.second.first).mp
    h.first).mp Seq.top.weak
  have b := ((Seq.mp.liftTree cutStep.intro.intro.proof).mp h.second.second.first).mp Seq.top
  have ind := Induction.proof (test 0) ⟨by decide,by decide,by decide,by decide,by decide⟩
  have t : Seq Γ (imp (nat 80) (test 80)) :=
    (((Seq.mp.liftTree ind).mp a).mp b).inst 80 (by decide)
  have e := h.second.second.second
  have y : Seq Γ (imp (query 87 80 27) (mem 27 100)) :=
    ((t.mp e.first).mp e.second.first).inst 27 (by decide)
  exact (y.mp e.second.second).intro.intro.intro.proof

private def ordinalInRank := all 34 (imp (mem 34 27) (mem 34 30))
private def cutBelow := all 20 (imp (mem 20 27) (transitive 20))
private def cutLinear := all 20 (all 21 (imp (conj (mem 20 82) (mem 21 82))
  (imp (neg (imp (neg (mem 20 21)) (eq 20 21))) (mem 21 20))))
private def fixes := all 20 (imp (mem 20 89) (query 86 20 20))
private def agreement := all 94 (imp (mem 94 30)
  (all 96 (iff (edge 53 94 96) (edge 86 94 96))))
private def cutDomain := conj (transitive 27) (conj cutBelow (conj ordinalInRank
  (conj (transitive 82) (mem 27 82))))
private def cutMove := conj cutLinear (conj (mem 89 82) (conj fixes agreement))
private def cutData := conj path (conj cutDomain cutMove)

private def atRank : Rule (conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))) ordinalInRank := by
  let p := conj OpenB.low OpenB.domainStage
  have d : Seq [p] (all 34 (imp (mem 34 1) (mem 34 3))) :=
    ((Seq.mp.liftTree FixedCut.domain).mp Seq.top).first
  let q := conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  have t : Seq [q] (imp ((p.change 1 27).change 3 30) ordinalInRank) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 d.intro.proof))).inst 27
      (by decide)).inst 30 (by decide)
  exact (t.mp ((Seq.mp.liftTree (Alpha.sound 64 q ((p.change 1 27).change 3 30)
    (by decide))).mp Seq.top)).intro.proof

private def readLaws : Rule (conj sizeFacts chain) laws := by
  let Γ := [conj sizeFacts chain]
  have h : Seq Γ (conj sizeFacts chain) := Seq.top
  have s : Seq Γ cutSingle := Alpha.convert h.second.first.first.second (by decide)
  have r : Seq Γ ranged := Alpha.convert h.second.first.second (by decide)
  let t := all 94 (imp (mem 94 81)
    (OpenB.read (B.EmbeddingFormula.iterateAt (87 : Fin 100) 86 94)))
  have i : Seq Γ iteration := (Seq.mp.liftTree (Alpha.sound 64 t iteration
    (by decide))).mp h.second.second.second.second.second
  exact (Seq.pair h.first.second.second.second.first (Seq.pair s (Seq.pair r i))).intro.proof

private def readPath : Rule (conj sizeFacts (conj chain last)) (conj path (mem 27 82)) := by
  let Γ := [conj sizeFacts (conj chain last)]
  have h : Seq Γ (conj sizeFacts (conj chain last)) := Seq.top
  have l := (Seq.mp.liftTree readLaws).mp (Seq.pair h.first h.second.first)
  have n : Seq Γ (nat 81) := Alpha.convert h.first.second.second.second.second (by decide)
  have f : Seq Γ (imp (nat 81) (transitive 81)) :=
    (Seq.mp.liftTree (Tree.generalize 0 NatTrans.derive)).inst 81 (by decide)
  have p := ((Seq.mp.liftTree predecessor).mp (f.mp n)).mp l
  have a : Seq Γ (iff (query 87 88 89) (edge 87 88 89)) :=
    (((Seq.mp.liftTree canonical).inst 87 (by decide)).inst 88 (by decide)).inst 89 (by decide)
  have i : Seq Γ cutInitial := Seq.pair h.second.first.second.first
    (a.second.mp h.second.first.second.second.first)
  have b : Seq Γ (iff (query 87 80 27) (edge 87 80 27)) :=
    (((Seq.mp.liftTree canonical).inst 87 (by decide)).inst 80 (by decide)).inst 27 (by decide)
  have e := b.second.mp h.second.second.second.first
  have m : Seq Γ (imp (query 87 80 27) (mem 27 82)) :=
    (l.second.second.first.inst 80 (by decide)).inst 27 (by decide)
  have x : Seq Γ (iff (mem 80 81) (imp (neg (mem 80 80)) (eq 80 80))) :=
    h.first.second.second.first.inst 80 (by decide)
  have y : Seq Γ (iff (mem 80 93) (imp (neg (mem 80 81)) (eq 80 81))) :=
    l.first.inst 80 (by decide)
  have one := x.second.mp (Seq.intro (Seq.ax (.refl 80)))
  have two := y.second.mp (Seq.intro (Seq.boom one.weak Seq.top))
  have z : Seq Γ (imp (succAt 0 80) (nat 80)) :=
    (((Seq.mp.liftTree Induction.natStep).inst 0 (by decide)).mp h.first.first).inst 80 (by decide)
  have d : Seq Γ path := Seq.pair i (Seq.pair l.second.first (Seq.pair p
    (Seq.pair (z.mp h.first.second.first) (Seq.pair two e))))
  exact (Seq.pair d (m.mp e)).intro.proof

private def gather : Rule restricted cutData := by
  let Γ := [restricted]
  have h : Seq Γ restricted := Seq.top
  have s := h.first.first
  have l := h.first.second.first.first
  have r := s.second.first.first.first
  have k := s.second.second.second.first.second.second.second.first
  have v := (Seq.mp.liftTree readPath).mp (Seq.pair s.first s.second.second.second)
  have a : Seq Γ (transitive 27) := Alpha.convert l.first.first (by decide)
  have b : Seq Γ cutBelow := Alpha.convert l.first.second.first (by decide)
  have c := (Seq.mp.liftTree atRank).mp (Seq.pair l h.first.second.second.first)
  have d : Seq Γ (transitive 82) := Alpha.convert r.first (by decide)
  have f : Seq Γ cutDomain := Seq.pair a (Seq.pair b (Seq.pair c (Seq.pair d v.second)))
  have t : Seq Γ cutLinear := Alpha.convert r.second.second (by decide)
  have u : Seq Γ fixes := Alpha.convert k.second.second.second (by decide)
  have g : Seq Γ cutMove := Seq.pair t (Seq.pair k.first (Seq.pair u h.second.second.second))
  exact (Seq.pair v.first (Seq.pair f g)).intro.proof

private def cutGuard := imp (neg (mem 100 27)) (eq 100 27)
private def inside := all 102 (imp (mem 102 100) (mem 102 27))
private def contained := conj (transitive 100) inside

private def cutFacts : Tree (imp cutDomain (imp cutGuard contained)) := by
  let Γ := [cutGuard,cutDomain]
  have h : Seq Γ cutDomain := Seq.top.weak
  have g : Seq Γ cutGuard := Seq.top
  have a : Seq Γ (imp (mem 100 27) (transitive 100)) := h.second.first.inst 100 (by decide)
  have b : Seq Γ (imp (mem 100 27) (all 2 (imp (mem 2 100) (mem 2 27)))) :=
    h.first.inst 100 (by decide)
  have trans : Seq Γ (transitive 100) := by
    have n : Seq (neg (transitive 100)::Γ) (neg (mem 100 27)) :=
      Seq.deny (a.weak.weak.mp Seq.top) Seq.top.weak
    exact Seq.raa h.first.weak (eqMove (g.weak.mp n) Seq.top (by decide))
  have u : Seq Γ inside := by
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.intro
    let Δ := [neg (mem 102 27),mem 102 100,cutGuard,cutDomain]
    have m : Seq Δ (mem 102 100) := Seq.top.weak
    have v : Seq (mem 100 27::Δ) (imp (mem 102 100) (mem 102 27)) :=
      (b.weak.weak.weak.mp Seq.top).inst 102 (by decide)
    have n : Seq Δ (neg (mem 100 27)) := Seq.deny (v.mp m.weak) Seq.top.weak
    exact Seq.raa (eqMove (g.weak.weak.mp n) m (by decide)) Seq.top
  exact (Seq.pair trans u).intro.intro.proof

private def moved := conj (mem 101 100) (neg (edge 53 101 101))
private def cutMeets := ex 101 moved
private def out := ex 102 (ex 103 (conj (mem 102 100)
  (conj (edge 53 102 103) (neg (mem 103 100)))))

private def cutStart : Tree (imp cutDomain (imp cutMove (imp contained (imp cutMeets (mem 89 100))))) := by
  let Γ := [moved,cutMeets,contained,cutMove,cutDomain]
  have a : Seq Γ moved := Seq.top
  have b : Seq Γ contained := Seq.top.weak.weak
  have c : Seq Γ cutMove := Seq.top.weak.weak.weak
  have d : Seq Γ cutDomain := Seq.top.weak.weak.weak.weak
  have z : Seq Γ (imp (mem 101 100) (mem 101 27)) := b.second.inst 101 (by decide)
  have x := z.mp a.first
  have l : Seq Γ (imp (mem 101 27) (mem 101 30)) :=
    d.second.second.first.inst 101 (by decide)
  have e : Seq Γ (iff (edge 53 101 101) (edge 86 101 101)) :=
    ((c.second.second.second.inst 101 (by decide)).mp (l.mp x)).inst 101 (by decide)
  have y : Seq Γ (iff (query 86 101 101) (edge 86 101 101)) :=
    (((Seq.mp.liftTree canonical).inst 86 (by decide)).inst 101 (by decide)).inst 101 (by decide)
  have f : Seq Γ (imp (mem 101 89) (query 86 101 101)) :=
    c.second.second.first.inst 101 (by decide)
  have n : Seq Γ (neg (mem 101 89)) :=
    Seq.deny (e.second.weak.mp (y.first.weak.mp (f.weak.mp Seq.top))) a.second.weak
  have r := d.second.second.second
  have t : Seq Γ (imp (mem 101 27) (mem 101 82)) :=
    ((r.first.inst 27 (by decide)).mp r.second).inst 101 (by decide)
  have s : Seq Γ (imp (conj (mem 101 82) (mem 89 82))
      (imp (neg (imp (neg (mem 101 89)) (eq 101 89))) (mem 89 101))) :=
    (c.first.inst 101 (by decide)).inst 89 (by decide)
  have cmp := s.mp (Seq.pair (t.mp x) c.second.first)
  have v : Seq Γ (imp (mem 89 101) (mem 89 100)) :=
    ((b.first.inst 101 (by decide)).mp a.first).inst 89 (by decide)
  have u : Seq Γ (mem 89 100) := by
    have ne : Seq (neg (mem 89 100)::Γ) (neg (imp (neg (mem 101 89)) (eq 101 89))) :=
      Seq.deny (eqMove (x := 101) (y := 89) (Seq.top.mp n.weak.weak)
        a.first.weak.weak (by decide)) Seq.top.weak
    exact Seq.raa (v.weak.mp (cmp.weak.mp ne)) Seq.top
  have first : Seq [cutMeets,contained,cutMove,cutDomain] (mem 89 100) :=
    Seq.obtainEx (Seq.top (p := cutMeets)) u (fresh (by decide)) (by decide)
  exact first.intro.intro.intro.intro.proof

private def cutClosed : Tree (imp ordinalInRank (imp agreement (imp inside
    (imp (neg out) closedUnder)))) := by
  let Γ := [neg out,inside,agreement,ordinalInRank]
  have d : Seq Γ closedUnder := by
    apply Seq.gen 102 _ (fresh (by decide))
    apply Seq.gen 103 _ (fresh (by decide))
    apply Seq.intro
    let Δ := conj (mem 102 100) (query 86 102 103)::Γ
    have p : Seq Δ (conj (mem 102 100) (query 86 102 103)) := Seq.top
    have u : Seq Δ inside := Seq.top.weak.weak
    have h : Seq Δ agreement := Seq.top.weak.weak.weak
    have a : Seq Δ ordinalInRank := Seq.top.weak.weak.weak.weak
    have b : Seq Δ (imp (mem 102 27) (mem 102 30)) := a.inst 102 (by decide)
    have r := b.mp (u.spec.mp p.first)
    have e : Seq Δ (iff (edge 53 102 103) (edge 86 102 103)) :=
      ((h.inst 102 (by decide)).mp r).inst 103 (by decide)
    have f : Seq Δ (iff (query 86 102 103) (edge 86 102 103)) :=
      (((Seq.mp.liftTree canonical).inst 86 (by decide)).inst 102 (by decide)).inst 103 (by decide)
    have bad : Seq (neg (mem 103 100)::Δ) out := Seq.witness 102 (Seq.witness 103
      (Seq.pair p.first.weak (Seq.pair (e.second.mp (f.first.mp p.second)).weak Seq.top)))
    exact Seq.raa bad Seq.top.weak.weak
  exact d.intro.intro.intro.intro.proof

private def cross : Rule cutData (escapes 53) := by
  have y : Seq [cutData] (escapes 53) := by
    apply Seq.gen 100 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    let Γ := [neg out,cutMeets,cutGuard,cutData]
    have h : Seq Γ cutData := Seq.top.weak.weak.weak
    have v := h.second.first
    have u := h.second.second
    have w := ((Seq.mp.liftTree cutFacts).mp v).mp Seq.top.weak.weak
    have i := ((((Seq.mp.liftTree cutStart).mp v).mp u).mp w).mp Seq.top.weak
    have c := ((((Seq.mp.liftTree cutClosed).mp v.second.second.first).mp
      u.second.second.second).mp w.second).mp Seq.top
    have e := (((Seq.mp.liftTree run).mp h.first).mp i).mp c
    have t : Seq Γ (imp (mem 27 100) (mem 27 27)) := w.second.inst 27 (by decide)
    have n : Seq Γ (neg (mem 27 27)) :=
      (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 27 (by decide)
    exact Seq.raa (t.mp e) n
  exact y.intro.proof

def escape : Rule restricted (escapes 53) := U1.cut gather cross

end Exit

/-- G07. The endpoint of the full prefix is gamma, even for the cut gamma. -/
def exitCut : Rule restricted (escapes 53) := Exit.escape

end LTF.UG1
