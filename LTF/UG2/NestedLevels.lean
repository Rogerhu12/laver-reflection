import LTF.UG2.LowerLevels
import LTF.UG2.PieceBound

/-! G18. Arbitrary witnessed layers are nested. The comparison uses
the single graph produced by orderedLevels. The monotonicity argument
is adapted from integration/UG3, LTF/UG3/Common.lean. -/
namespace LTF.UG2.NestedLevels
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer piece pieceAt)
open Height (D)
open Square (orderData)
open Bounds (fresh)
set_option maxRecDepth 8192

def sub (x y : Nat) := all 84 (imp (mem 84 x) (mem 84 y))

def levelsInside : Rule layered (all 121 (imp (ex 128 (layer 128 121)) (mem 121 D))) := by
  let Γ := [ex 128 (layer 128 121),layered]
  have h : Seq Γ layered := Seq.top.weak
  have t := ((Seq.mp.liftTree Square.layerFacts).mp h).spec.spec
  have b : Seq Γ (mem 121 D) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (t.weak.mp Seq.top).first
  exact (Seq.gen 121 b.intro (fresh (by decide +kernel))).intro.proof

def allPieces : Rule layered (all 41 (all 121 (all 122
    (imp (pieceAt 41 121 122) (mem 122 D))))) := by
  let Γ := [pieceAt 41 121 122,layered]
  have h : Seq Γ layered := Seq.top.weak
  have t := ((Seq.mp.liftTree Square.layerFacts).mp h).spec.spec
  have b := ((Seq.mp.liftTree Square.pieceMem).mp h).spec.spec
  have z : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let a := conj (layer 128 121) (piece 41 121 122)
    have c : Seq (a::Γ) a := Seq.top
    exact b.weak.mp (Seq.pair (t.weak.mp c.first).first c.second)
  have v := Seq.gen 121 (Seq.gen 122 z.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 41 v (fresh (by decide +kernel))).intro.proof

private def leAt (i j : Nat) := imp (neg (mem i j)) (eq i j)
private def move (i j a b x : Nat) := imp (RankPair.rule i a) (imp (RankPair.rule j b)
  (imp (Endpoint.trans j) (imp (leAt i j) (imp (mem x a) (mem x b)))))

private def monotone : Tree (all 64 (all 65 (all 66 (all 67 (all 68
    (move 64 65 66 67 68)))))) := by
  let Γ := [mem 68 66, leAt 64 65, Endpoint.trans 65, RankPair.rule 65 67, RankPair.rule 64 66]
  have h : Seq Γ (RankPair.rule 64 66) := Seq.top.weak.weak.weak.weak
  have k : Seq Γ (RankPair.rule 65 67) := Seq.top.weak.weak.weak
  have t : Seq Γ (Endpoint.trans 65) := Seq.top.weak.weak
  have le : Seq Γ (leAt 64 65) := Seq.top.weak
  have a : Seq Γ (iff (mem 68 66) (RankPair.test 64 68)) := h.inst 68 (by decide +kernel)
  have b : Seq Γ (iff (mem 68 67) (RankPair.test 65 68)) := k.inst 68 (by decide +kernel)
  have tr : Seq Γ (imp (mem 64 65) (all 41 (imp (mem 41 64) (mem 41 65)))) :=
    t.inst 64 (by decide +kernel)
  have d : Seq Γ (mem 68 67) := by
    apply b.second.mp
    apply Seq.obtainEx (a.first.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let w := RankPair.earlier 64 68 2 13
    let Δ := w :: ex 13 w :: Γ
    have u : Seq Δ w := Seq.top
    have j : Seq (mem 64 65::Δ) (imp (mem 2 64) (mem 2 65)) :=
      (tr.weak.weak.weak.mp Seq.top).inst 2 (by decide +kernel)
    have n : Seq (neg (mem 2 65)::Δ) (neg (mem 64 65)) :=
      Seq.deny ((j.mp u.first.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
    have m : Seq (neg (mem 2 65)::Δ) (mem 2 65) :=
      eqMove (le.weak.weak.weak.mp n) u.first.weak rfl
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair (Seq.raa m Seq.top) u.second))
  exact .generalize 64 (.generalize 65 (.generalize 66 (.generalize 67
    (.generalize 68 d.intro.intro.intro.intro.intro.proof))))

private def sides := conj (layer 128 121) (layer 129 60)
private def position := imp (neg (sub 121 60)) (sub 60 121)

private def overlap : Rule orderData (imp sides position) := by
  let Γ := [neg (sub 121 60),sides,orderData]
  have h : Seq Γ orderData := Seq.top.weak.weak
  have d : Seq Γ sides := Seq.top.weak
  have a : Seq Γ (imp (layer 128 121) (RankPair.rule 128 121)) := h.second.second.spec.spec
  have b : Seq Γ (imp (layer 129 60) (RankPair.rule 129 60)) :=
    (h.second.second.inst 129 (by decide +kernel)).inst 60 (by decide +kernel)
  have t : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) := h.second.first.inst 128 (by decide +kernel)
  have u : Seq Γ (imp (mem 129 27) (Endpoint.trans 129)) := h.second.first.inst 129 (by decide +kernel)
  have l : Seq Γ (imp (conj (mem 128 27) (mem 129 27))
      (imp (neg (leAt 128 129)) (mem 129 128))) :=
    (h.first.inst 128 (by decide +kernel)).inst 129 (by decide +kernel)
  have f : Seq Γ (move 128 129 121 60 84) :=
    (((((Seq.mp.liftTree monotone).inst 128 (by decide +kernel)).inst 129 (by decide +kernel)).inst 121
      (by decide +kernel)).inst 60 (by decide +kernel)).inst 84 (by decide +kernel)
  have g : Seq Γ (move 129 128 60 121 84) :=
    (((((Seq.mp.liftTree monotone).inst 129 (by decide +kernel)).inst 128 (by decide +kernel)).inst 60
      (by decide +kernel)).inst 121 (by decide +kernel)).inst 84 (by decide +kernel)
  have x := a.mp d.first
  have y := b.mp d.second
  have r := ((f.mp x).mp y).mp (u.mp d.second.first)
  have j : Seq (leAt 128 129::Γ) (sub 121 60) :=
    Seq.gen 84 (r.weak.mp Seq.top) (fresh (by decide +kernel))
  have n : Seq Γ (neg (leAt 128 129)) := Seq.deny j Seq.top.weak
  have v := (l.mp (Seq.pair d.first.first d.second.first)).mp n
  have back : Seq Γ (leAt 129 128) := Seq.intro (Seq.boom v.weak Seq.top)
  have z := (((g.mp y).mp x).mp (t.mp d.first.first)).mp back
  exact (Seq.gen 84 z (fresh (by decide +kernel))).intro.intro.intro.proof

private def atPair : Rule layered (imp sides position) :=
  LTF.U1.cut Square.orderedLevels (forgetOne RankRule.H (by decide +kernel) overlap)

def allNested : Rule layered (all 60 (imp (ex 128 (layer 128 60))
    (all 121 (imp (ex 128 (layer 128 121)) (imp (neg (sub 121 60)) (sub 60 121)))))) := by
  let p := ex 128 (layer 128 121)
  let q := ex 128 (layer 128 60)
  let Γ := [p,q,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have j : Seq Γ q := Seq.top.weak
  have d : Seq Γ (ex 129 (layer 129 60)) := by
    apply Seq.obtainEx j _ (fresh (by decide +kernel)) (by decide +kernel)
    let n := all 129 (neg (layer 129 60))
    have a : Seq (n::layer 128 60::Γ) n := Seq.top
    exact Seq.deny Seq.top.weak (a.inst 128 (by decide +kernel))
  have z : Seq Γ position := by
    apply Seq.obtainEx (Seq.top : Seq Γ p) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx d.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact ((Seq.mp.liftTree atPair).mp h.weak.weak).mp (Seq.pair Seq.top.weak Seq.top)
  have u := Seq.gen 121 z.intro (fresh (by decide +kernel))
  exact (Seq.gen 60 u.intro (fresh (by decide +kernel))).intro.proof

end LTF.UG2.NestedLevels
