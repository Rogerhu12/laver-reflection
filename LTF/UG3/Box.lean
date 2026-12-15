import LTF.UG3.Support

namespace LTF.UG3.Big
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D inSquare)
open Square (readyRank)
set_option maxRecDepth 8192

private def box (x y z : Nat) := conj (mem z D) (conj (mem x z) (mem y z))
private def pairs := all 15 (all 16 (imp (inSquare D) (ex 122 (box 15 16 122))))

private def pairAtRank : Rule readyRank pairs := by
  have h : Seq [readyRank] readyRank := Seq.top
  have e : Seq [readyRank] (imp ((RankPair.input.change 30 27).change 31 D)
      (RankPair.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPair.derive))).inst 27
      (by decide)).inst D (by decide)
  let p := conj (mem 32 D) (mem 33 D)
  have a : Seq [p,readyRank] (ex 38 (box 32 33 38)) := by
    apply Seq.obtainEx ((e.mp h.first).spec.spec.weak.mp (Seq.top (p := p))) _
      (fresh (by decide)) (by decide)
    let t := conj RankPair.doubleton (mem 38 D)
    have b : Seq [t,p,readyRank] t := Seq.top
    have c : Seq [t,p,readyRank] (iff (mem 32 38) (imp (neg (eq 32 32)) (eq 32 33))) :=
      b.first.inst 32 (by decide)
    have d : Seq [t,p,readyRank] (iff (mem 33 38) (imp (neg (eq 33 32)) (eq 33 33))) :=
      b.first.inst 33 (by decide)
    have x := c.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 32)) Seq.top))
    have y := d.second.mp (Seq.intro (Seq.ax (.refl 33)))
    exact Seq.witness 38 (Seq.pair b.second (Seq.pair x y))
  have b := Seq.gen 32 (Seq.gen 33 a.intro (fresh (by decide))) (fresh (by decide))
  have d : Seq [readyRank] pairs := Alpha.convert b (by decide)
  exact d.intro.proof

private def containsEmpty : Rule readyRank (imp (mem 15 D) (imp (vacuous 16) (mem 16 D))) := by
  let Γ := [vacuous 16,mem 15 D,readyRank]
  have h : Seq Γ readyRank := Seq.top.weak.weak
  have u : Seq Γ (vacuous 16) := Seq.top
  have s : Seq Γ (imp ((LevelSubset.input.change 30 27).change 31 D)
      (LevelSubset.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 LevelSubset.derive))).inst 27
      (by decide)).inst D (by decide)
  have v := s.mp (Seq.pair h.first.first h.first.second.first)
  have k : Seq Γ (imp (mem 15 D) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 15))) (mem 33 D)))) :=
    v.inst 15 (by decide)
  have a : Seq Γ (imp (all 34 (imp (mem 34 16) (mem 34 15))) (mem 16 D)) :=
    (k.mp Seq.top.weak).inst 16 (by decide)
  have n : Seq Γ (neg (mem 34 16)) := u.inst 34 (by decide)
  have b : Seq Γ (all 34 (imp (mem 34 16) (mem 34 15))) :=
    Seq.gen 34 (Seq.intro (Seq.boom Seq.top n.weak)) (fresh (by decide))
  exact (a.mp b).intro.intro.intro.proof

def bounds := conj (vacuous 16) (conj (mem 16 D) (box 15 16 122))
def around := all 15 (imp (mem 15 D) (ex 16 (ex 122 bounds)))

private def surround : Rule readyRank around := by
  have h : Seq [readyRank] readyRank := Seq.top
  have z : Seq [] (ex 16 (vacuous 16)) :=
    Alpha.convert (Seq.ax .empty) (by decide)
  have y : Seq [mem 15 D,readyRank] (ex 16 (ex 122 bounds)) := by
    apply Seq.obtainEx (Seq.mp.liftTree z.proof) _ (fresh (by decide)) (by decide)
    let Γ := [vacuous 16,mem 15 D,readyRank]
    have e : Seq Γ (vacuous 16) := Seq.top
    have x : Seq Γ (mem 15 D) := Seq.top.weak
    have d := (((Seq.mp.liftTree containsEmpty).mp h.weak.weak).mp x).mp e
    have p := ((Seq.mp.liftTree pairAtRank).mp h.weak.weak).spec.spec.mp (Seq.pair x d)
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    exact Seq.witness 16 (Seq.witness 122 (Seq.pair e.weak (Seq.pair d.weak Seq.top)))
  exact (Seq.gen 15 y.intro (fresh (by decide))).intro.proof

/-- In a limit rank level each point and the empty set have a common
    member of that very level as an upper bound. -/
def boxWithEmpty : Rule layered around := by
  have h : Seq [layered] (ex RankRule.H readyRank) := ⟨Square.ranksAt⟩
  have y : Seq [readyRank,layered] around := (Seq.mp.liftTree surround).mp Seq.top
  exact (Seq.obtainEx h y (fresh (by decide)) (by decide)).intro.proof

end LTF.UG3.Big
