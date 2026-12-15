import LTF.C.PairEnvelope
import LTF.C.SlotPair
import LTF.U1.Geometry

/-! Three powers suffice for a collection of relations on a common
domain. The domain need not be a rank stage. Each use of a power keeps
only the upper inclusion. -/
namespace LTF.UG2.Bounds
open LTF.C.Hilbert Formula
open RankRule (sub)
open PairEnvelope (cover)
open Ordered (op)
open Restriction (unordered)

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def layers (d a b c : Nat) := conj (cover d a) (conj (cover a b) (cover b c))

def power : Tree (ex 61 (cover 60 61)) := by
  let law := all 55 (iff (mem 55 61) (sub 55 60))
  have h : Seq [] (ex 1 (all 2 (iff (mem 2 1) (all 3 (imp (mem 3 2) (mem 3 60)))))) :=
    (Seq.ax .power).inst 60 (by decide +kernel)
  have k : Seq [] (ex 61 law) := Alpha.convert h (by decide +kernel)
  have s : Seq [law] law := Seq.top
  exact (Seq.obtainEx k (Seq.witness 61 (Seq.gen 55 s.spec.second
    (fresh (by decide +kernel)))) (fresh (by decide +kernel)) (by decide +kernel)).proof

def tower : Tree (ex 61 (ex 62 (ex 63 (layers 60 61 62 63)))) := by
  have p : Seq [] (all 60 (ex 61 (cover 60 61))) := ⟨Tree.generalize 60 power⟩
  have v : Seq [] (all 60 (ex 62 (cover 60 62))) := Alpha.convert p (by decide +kernel)
  have w : Seq [] (all 60 (ex 63 (cover 60 63))) := Alpha.convert p (by decide +kernel)
  have q : Seq [] (ex 62 (cover 61 62)) := v.inst 61 (by decide +kernel)
  have r : Seq [] (ex 63 (cover 62 63)) := w.inst 62 (by decide +kernel)
  have h : Seq [] (ex 61 (ex 62 (ex 63 (layers 60 61 62 63)))) := by
    apply Seq.obtainEx p.spec _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx q.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx r.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 61 (Seq.witness 62 (Seq.witness 63
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact h.proof

def pairBound (d b : Nat) :=
  all 130 (all 131 (imp (conj (mem 130 d) (mem 131 d))
    (ex 16 (conj (mem 16 b) (op 16 130 131)))))

def pairs : Tree (imp (layers 60 61 62 63) (pairBound 60 62)) := by
  let Γ := [conj (mem 130 60) (mem 131 60),layers 60 61 62 63]
  have w : Seq Γ (ex 30 (op 30 130 131)) :=
    ((Seq.mp.liftTree (Tree.generalize 31 (Tree.generalize 32 SlotPair.pair))).inst
      130 (by decide +kernel)).inst 131 (by decide +kernel)
  have u : Seq Γ (ex 16 (op 16 130 131)) := Alpha.convert w (by decide +kernel)
  have s : Seq Γ (layers 60 61 62 63) := Seq.top.weak
  have k : Seq Γ (imp (conj (cover 60 61) (cover 61 62))
      (imp (conj (mem 130 60) (mem 131 60)) (imp (op 16 130 131) (mem 16 62)))) :=
    (((Seq.mp.liftTree (Tree.generalize 37 (Tree.generalize 38
      (Tree.generalize 34 PairEnvelope.boundPair)))).inst 130 (by decide +kernel)).inst
      131 (by decide +kernel)).inst 16 (by decide +kernel)
  have d := (k.mp (Seq.pair s.first s.second.first)).mp Seq.top
  have y : Seq Γ (ex 16 (conj (mem 16 62) (op 16 130 131))) := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 16 (Seq.pair (d.weak.mp Seq.top) Seq.top)
  exact (Seq.gen 130 (Seq.gen 131 y.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

private def expanded := conj (unordered 8 15 15 10)
  (conj (unordered 9 15 16 11) (unordered 13 8 9 12))

/-- Change the singleton in a trace pair to the repeated-coordinate
unordered pair in Ordered.op, retaining the original pair object. -/
def canonical : Tree (imp (Height.pairAt 13) (op 13 15 16)) := by
  let rest := conj (unordered 9 15 16 11) (unordered 13 8 9 12)
  let h := conj (singleton 8 15 10) (ex 9 rest)
  have d : Seq [Height.pairAt 13] (ex 8 (ex 9 expanded)) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have a : Seq [h,Height.pairAt 13] h := Seq.top
    have u : Seq [h,Height.pairAt 13] (unordered 8 15 15 10) := by
      apply Seq.gen 10 _ (fresh (by decide +kernel))
      apply Seq.pair
      · exact Seq.intro (Seq.intro (a.first.spec.first.weak.weak.mp Seq.top.weak))
      · exact Seq.intro (a.first.spec.second.weak.mp (Seq.raa (Seq.top.weak.mp Seq.top) Seq.top))
    apply Seq.obtainEx a.second _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 8 (Seq.witness 9 (Seq.pair u.weak Seq.top))
  have r : Seq [Height.pairAt 13] (op 13 15 16) := Alpha.convert d (by decide +kernel)
  exact r.intro.proof

def cleanBound : Tree (imp (layers 30 60 61 62) (all 112 (imp (Height.clean 112)
    (mem 112 62)))) := by
  let Γ := [Height.clean 112,layers 30 60 61 62]
  have s : Seq Γ (layers 30 60 61 62) := Seq.top.weak
  have k : Seq Γ (imp (conj (cover 30 60) (cover 60 61))
      (imp (Height.inSquare 30) (imp (op 13 15 16) (mem 13 61)))) :=
    ((((((Seq.mp.liftTree (Tree.generalize 60 (Tree.generalize 61 (Tree.generalize 62
      (Tree.generalize 37 (Tree.generalize 38 (Tree.generalize 34 PairEnvelope.boundPair))))))).inst
      30 (by decide +kernel)).inst 60 (by decide +kernel)).inst 61 (by decide +kernel)).inst 15 (by decide +kernel)).inst
      16 (by decide +kernel)).inst 13 (by decide +kernel)
  have c : Seq Γ (Height.clean 112) := Seq.top
  have t : Seq Γ (imp (mem 13 112) (Height.keep 13)) := c.inst 13 (by decide +kernel)
  have a : Seq (mem 13 112 :: Γ) (mem 13 61) := by
    apply Seq.obtainEx (t.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have r := k.mp (Seq.pair s.first s.second.first)
    exact (r.weak.weak.weak.mp Seq.top.first).mp ((Seq.mp.liftTree canonical).mp Seq.top.second)
  have b := Seq.gen 13 a.intro (fresh (by decide +kernel))
  have sub' : Seq Γ (sub 112 61) := Alpha.convert b (by decide +kernel)
  have m : Seq Γ (imp (sub 112 61) (mem 112 62)) := s.second.second.inst 112 (by decide +kernel)
  exact (Seq.gen 112 (m.mp sub').intro (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Bounds
