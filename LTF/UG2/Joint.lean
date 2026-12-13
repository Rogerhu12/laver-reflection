import LTF.UG2.NestedLevels

/-! G14. If the same graph is registered for each coordinate, the
larger of the two levels witnesses a single query at that graph. -/
namespace LTF.UG2.Joint
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer piece pieceAt coords)
open Descent (edge)
open Height (segments inSquare tests D)
open Bounds (fresh)
open NestedLevels (sub)
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

private def renameWide {Γ : List Formula} {p q : Formula} (d : Seq Γ p)
    (h : Alpha.check 96 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 96 p q h)).mp d


def registered := conj (edge segments 15 17) (edge segments 16 17)
def common := ex 121 (conj (pieceAt 41 121 17) (inSquare 121))
private def left := conj (pieceAt 41 60 17) (mem 15 60)
private def right := conj (pieceAt 41 121 17) (mem 16 121)

private def witnessed : Rule (pieceAt 41 121 17) (ex 128 (layer 128 121)) :=
  Stage.liftEx 128 project

private def merge : Rule layered (imp left (imp right common)) := by
  let Γ := [right,left,layered]
  have r : Seq Γ right := Seq.top
  have l : Seq Γ left := Seq.top.weak
  have h : Seq Γ layered := Seq.top.weak.weak
  have w : Seq Γ (imp (pieceAt 41 60 17) (ex 128 (layer 128 60))) :=
    (Seq.mp.liftTree (.generalize 121 witnessed)).inst 60 (by decide)
  have b := ((Seq.mp.liftTree NestedLevels.allNested).mp h).spec.mp (w.mp l.first)
  have k := b.spec.mp ((Seq.mp.liftTree witnessed).mp r.first)
  have u : Seq (sub 121 60::Γ) (imp (mem 16 121) (mem 16 60)) :=
    (Seq.top : Seq (sub 121 60::Γ) (sub 121 60)).inst 16 (by decide)
  have a : Seq (sub 121 60::Γ) (ex 60 (conj (pieceAt 41 60 17) (inSquare 60))) :=
    Seq.witness 60 (Seq.pair l.first.weak (Seq.pair l.second.weak (u.mp r.second.weak)))
  have c : Seq (sub 121 60::Γ) common := renameWide a (by decide +kernel)
  have n : Seq (neg common::Γ) (neg (sub 121 60)) :=
    Seq.deny (c.intro.weak.weak.mp Seq.top) Seq.top.weak
  have v : Seq (neg common::Γ) (imp (mem 15 60) (mem 15 121)) :=
    (k.weak.mp n).inst 15 (by decide)
  have d : Seq (neg common::Γ) common := Seq.witness 121
    (Seq.pair r.first.weak (Seq.pair (v.mp l.second.weak) r.second.weak))
  exact (Seq.raa d Seq.top).intro.intro.intro.proof

private def base := conj layered (coords 41)
private def rules := conj (iff (edge segments 15 17) (ex 60 left))
  (iff (edge segments 16 17) (ex 121 right))

private def twoRules : Rule (coords 41) rules := by
  have h : Seq [coords 41] (coords 41) := Seq.top
  have a : Seq [coords 41] (iff (edge segments 15 17) (ex 60 left)) :=
    renameWide ((h.inst 15 (by decide)).inst 17 (by decide)) (by decide +kernel)
  have b : Seq [coords 41] (iff (edge segments 16 17) (ex 121 right)) :=
    renameWide ((h.inst 16 (by decide)).inst 17 (by decide)) (by decide +kernel)
  exact (Seq.pair a b).intro.proof

private def forward : Rule base (imp registered common) := by
  let Γ := [registered,base]
  have h : Seq Γ base := Seq.top.weak
  have t := (Seq.mp.liftTree twoRules).mp h.second
  have w : Seq Γ registered := Seq.top
  have u : Seq Γ common := by
    apply Seq.obtainEx (t.first.first.mp w.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (t.second.first.weak.mp w.second.weak) _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree merge).mp h.first.weak.weak).mp Seq.top.weak).mp Seq.top
  exact u.intro.intro.proof

private def reverse : Rule base (imp common registered) := by
  let Γ := [common,base]
  have h : Seq Γ base := Seq.top.weak
  have t := (Seq.mp.liftTree twoRules).mp h.second
  have u : Seq Γ registered := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let b := conj (pieceAt 41 121 17) (inSquare 121)
    have w : Seq (b::Γ) b := Seq.top
    have x : Seq (b::Γ) (ex 121 (conj (pieceAt 41 121 17) (mem 15 121))) :=
      Seq.witness 121 (Seq.pair w.first w.second.first)
    have y : Seq (b::Γ) (ex 121 right) := Seq.witness 121 (Seq.pair w.first w.second.second)
    exact Seq.pair (t.first.second.weak.mp (renameWide x (by decide +kernel)))
      (t.second.second.weak.mp y)
  exact u.intro.intro.proof

def same : Rule layered (imp (coords 41) (tests D (iff registered common))) := by
  let Γ := [coords 41,layered]
  have h : Seq Γ base := Seq.pair Seq.top.weak Seq.top
  have a := ((Seq.mp.liftTree (both forward reverse)).mp h)
  have b : Seq Γ (imp (inSquare D) (iff registered common)) := a.weak.intro
  exact (Seq.gen 15 (Seq.gen 16 b (fresh (by decide))) (fresh (by decide))).intro.intro.proof

end LTF.UG2.Joint