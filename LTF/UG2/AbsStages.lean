import LTF.UG2.Relation
import LTF.UG2.Space
import LTF.UG2.Canonical

/-! Arbitrary rank witnesses in a limit stage. The input index is
an arbitrary set. Induction takes place on the indices of the ambient
hierarchy. For each level, every graph value at a subset of the level
is again a subset of the level. The minimum argument follows the
transitive-minimum construction used in Column.UpperBound. -/
namespace LTF.UG2.Absolute.StageBound
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open EntryCanon (query)
open RankRule (H sub)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def data := conj RankCover.input (Endpoint.rule 70)
private def input (a v x y : Nat) := conj (query H a v) (conj (sub x v) (query 70 x y))
private def good (a : Nat) := all 51 (all 52 (all 53 (imp (input a 51 52 53) (sub 53 51))))
private def bad := neg (good 0)
private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩
private def first := conj (conj (mem 1 30) (neg (good 1)))
  (all 2 (imp (mem 2 1) (neg (neg (good 2)))))

private def inner := conj (mem 54 52) (conj (query 70 54 55) (sub 67 55))
private def outer := RankPair.earlier 1 54 56 57
private def args := [mem 67 53,input 1 51 52 53,first,data]

private def descend : Seq (outer::inner::args) (RankPair.test 1 67) := by
  let Γ := outer::inner::args
  have f : Seq Γ first := Seq.top.weak.weak.weak.weak
  have a : Seq Γ outer := Seq.top
  have b : Seq Γ inner := Seq.top.weak
  have u : Seq Γ (imp (mem 56 1) (neg (neg (good 56)))) := f.second.inst 56 (by decide)
  have w : Seq Γ (imp (input 56 57 54 55) (sub 55 57)) :=
    ((((u.mp a.first).dne).inst 57 (by decide)).inst 54 (by decide)).inst 55 (by decide)
  have m := w.mp (Seq.pair a.second.first (Seq.pair a.second.second b.second.first))
  have z : Seq Γ (sub 67 57) :=
    Seq.gen 16 (Seq.intro (m.spec.weak.mp (b.second.second.spec.weak.mp Seq.top)))
      (fresh (by decide))
  have p : Seq Γ (RankPair.earlier 1 67 56 57) := Seq.pair a.first (Seq.pair a.second.first z)
  have q : Seq Γ (ex 56 (ex 57 (RankPair.earlier 1 67 56 57))) :=
    Seq.witness 56 (Seq.witness 57 p)
  exact Alpha.convert q (by decide)

private def atMember : Seq (inner::args) (RankPair.test 1 67) := by
  let Γ := inner::args
  have a : Seq Γ inner := Seq.top
  have h : Seq Γ data := Seq.top.weak.weak.weak.weak
  have t : Seq Γ (input 1 51 52 53) := Seq.top.weak.weak
  have r : Seq Γ (imp (query H 1 51) (RankPair.rule 1 51)) :=
    h.first.first.first.spec.inst 51 (by decide)
  have m : Seq Γ (imp (mem 54 52) (mem 54 51)) := t.second.first.inst 54 (by decide)
  have b : Seq Γ (iff (mem 54 51) (RankPair.test 1 54)) :=
    (r.mp t.first).inst 54 (by decide)
  have k : Seq Γ (ex 56 (ex 57 outer)) := Alpha.convert (b.first.mp (m.mp a.first)) (by decide)
  exact (Height.unpack [56,57] descend (by decide)).intro.mp k

private def recover : Seq args (mem 67 51) := by
  have h : Seq args data := Seq.top.weak.weak.weak
  have t : Seq args (input 1 51 52 53) := Seq.top.weak
  have s : Seq args (imp (query 70 52 53) (all 15 (iff (mem 15 53)
      (ex 2 (ex 13 (conj (mem 2 52) (conj (query 70 2 13) (sub 15 13)))))))) :=
    (h.second.inst 52 (by decide)).inst 53 (by decide)
  have w : Seq args (iff (mem 67 53) (ex 54 (ex 55 inner))) :=
    Alpha.convert ((s.mp t.second.second).inst 67 (by decide)) (by decide)
  have d := (Height.unpack [54,55] atMember (by decide)).intro.mp (w.first.mp Seq.top)
  have r : Seq args (imp (query H 1 51) (RankPair.rule 1 51)) :=
    h.first.first.first.spec.inst 51 (by decide)
  have b : Seq args (iff (mem 67 51) (RankPair.test 1 67)) :=
    (r.mp t.first).inst 67 (by decide)
  exact b.second.mp d

private def noFirst : Seq [data] (all 1 (neg first)) := by
  have f : Seq [first,data] first := Seq.top
  have u : Seq [input 1 51 52 53,first,data] (sub 53 51) :=
    Alpha.convert (Seq.gen 67 recover.intro (fresh (by decide))) (by decide)
  have k := Seq.gen 53 u.intro (fresh (by decide))
  have b := Seq.gen 51 (Seq.gen 52 k (fresh (by decide))) (fresh (by decide))
  exact Seq.gen 1 (Seq.deny b f.first.second) (fresh (by decide))

private def inhabited := ex 0 (conj (mem 0 30) bad)
private def noBad : Seq [data] (neg inhabited) := by
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [data] (imp (transitive 30) (imp inhabited (ex 1 first))) :=
    (Seq.mp.liftTree t).inst 30 (by decide)
  have h : Seq [data] data := Seq.top
  have z : Seq [data] (transitive 30) := Alpha.convert h.first.second (by decide)
  exact Seq.deny noFirst.weak ((u.mp z).weak.mp Seq.top)

private def allGood : Seq [data] (all 0 (imp (mem 0 30) (good 0))) := by
  apply Seq.gen 0 _ (fresh (by decide))
  apply Seq.intro
  have w : Seq [bad,mem 0 30,data] inhabited := Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
  exact Seq.raa w noBad.weak.weak

private def atTop : Rule data (imp (mem 61 31) (imp (query 70 61 62) (mem 62 31))) := by
  let Γ := [query 70 61 62,mem 61 31,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have a : Seq Γ (imp (query H 30 31) (RankPair.rule 30 31)) :=
    (h.first.first.first.inst 30 (by decide)).inst 31 (by decide)
  have b := a.mp h.first.first.second.first
  have x : Seq Γ (iff (mem 61 31) (RankPair.test 30 61)) := b.inst 61 (by decide)
  have y : Seq Γ (iff (mem 62 31) (RankPair.test 30 62)) := b.inst 62 (by decide)
  let Δ := RankPair.earlier 30 61 2 13::Γ
  have p : Seq Δ (RankPair.earlier 30 61 2 13) := Seq.top
  have u : Seq Δ (imp (mem 2 30) (good 2)) := allGood.weak.weak.weak.inst 2 (by decide)
  have t : Seq Δ (imp (input 2 13 61 62) (sub 62 13)) :=
    (((u.mp p.first).inst 13 (by decide)).inst 61 (by decide)).inst 62 (by decide)
  have m := t.mp (Seq.pair p.second.first (Seq.pair p.second.second Seq.top.weak))
  have v : Seq Δ (RankPair.test 30 62) :=
    Seq.witness 2 (Seq.witness 13 (Seq.pair p.first (Seq.pair p.second.first m)))
  have z := (Height.unpack [2,13] v (by decide)).intro.mp (x.first.mp Seq.top.weak)
  exact (y.second.mp z).intro.intro.intro.proof

private def function := conj (all 36 (imp (mem 36 70)
  (ex 37 (ex 38 (conj (mem 37 69) (Ordered.op 36 37 38)))))) (Coordinate.total 70 69)
private def witness := conj (succAt 61 69) (conj function
  (conj (query 70 61 62) (Endpoint.rule 70)))
private def matrix : Rule (Small.rank 61 62) (ex 69 (ex 70 witness)) :=
  Canonical.convert (Small.rank 61 62) (ex 69 (ex 70 witness))
    (by decide +kernel) (by decide +kernel) (by rfl)

private def formal : Rule RankCover.input (stages 31) := by
  let Γ := [Small.rank 61 62,mem 61 31,RankCover.input]
  have l : Seq Γ RankCover.input := Seq.top.weak.weak
  have h : Seq (witness::Γ) witness := Seq.top
  have z := (((Seq.mp.liftTree atTop).mp (Seq.pair l.weak h.second.second.second)).mp
    (Seq.top (p := mem 61 31)).weak.weak).mp h.second.second.first
  have t := (Height.unpack [69,70] z (by decide)).intro.mp
    ((Seq.mp.liftTree matrix).mp Seq.top)
  exact (Seq.gen 61 (Seq.gen 62 t.intro.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def full : Rule (conj OpenB.low OpenB.domainStage) (stages 3) := by
  let p := (RankCover.input.change 30 1).change 31 3
  let q := conj OpenB.low OpenB.domainStage
  have h : Seq [q] (ex H p) := ⟨Square.rankInput⟩
  have d : Seq [p,q] (imp p (stages 3)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 formal))).inst 1 (by decide)).inst 3
      (by decide)
  exact (Seq.obtainEx h (d.mp Seq.top) (fresh (by decide)) (by decide)).intro.proof

end LTF.UG2.Absolute.StageBound

namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)

def allStages : Rule (conj OpenB.low OpenB.domainStage) (stages 3) := StageBound.full

end LTF.UG2.Absolute
