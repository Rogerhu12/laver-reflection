import LTF.C.PairEnvelope
import LTF.C.Stage

/-! An ambient set containing every ordered pair of carrier elements.
The only set-theoretic inputs are Pairing and two uses of Power Set. -/
namespace LTF.C.Hilbert.ColumnSpace
open Formula
open Stage (elt carrier)
open PairEnvelope (cover)
open Restriction (unordered)
open Ordered (op)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def one := unordered 17 42 42 19
private def two := unordered 18 42 43 19
private def outer := unordered 16 17 18 19

def pair : Tree (ex 16 (op 16 42 43)) := by
  have u : Seq [] (ex 17 one) :=
    Alpha.convert (((Seq.ax .pair).inst 42 (by decide)).inst 42 (by decide)) (by decide)
  have v : Seq [] (ex 18 two) :=
    Alpha.convert (((Seq.ax .pair).inst 42 (by decide)).inst 43 (by decide)) (by decide)
  have w : Seq [] (ex 16 outer) :=
    Alpha.convert (((Seq.ax .pair).inst 17 (by decide)).inst 18 (by decide)) (by decide)
  have d : Seq [] (ex 16 (op 16 42 43)) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx v.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx w.weak.weak _ (fresh (by decide)) (by decide)
    have h : Seq [outer,two,one] (conj one (conj two outer)) :=
      Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
    exact Seq.witness 16 (Seq.witness 17 (Seq.witness 18 h))
  exact d.proof

private def power (x y : Nat) := all 55 (iff (mem 55 y) (RankRule.sub 55 x))
private def covers := conj (cover carrier 61) (cover 61 62)

private def pairBound : Tree (imp covers (imp (conj (elt 42) (elt 43))
    (imp (op 16 42 43) (mem 16 62)))) := by
  let d := Tree.generalize 60 (Tree.generalize 37 (Tree.generalize 38
    (Tree.generalize 34 PairEnvelope.boundPair)))
  exact (((((Seq.mp.liftTree (Δ:=[]) d).inst carrier (by decide)).inst 42
    (by decide)).inst 43 (by decide)).inst 16 (by decide)).proof

def square := all 42 (all 43 (imp (conj (elt 42) (elt 43)) (EntryCanon.query 62 42 43)))

private def cells : Tree (imp covers square) := by
  let Γ := [conj (elt 42) (elt 43),covers]
  have b : Seq Γ (imp (op 16 42 43) (mem 16 62)) :=
    ((Seq.mp.liftTree pairBound).mp Seq.top.weak).mp Seq.top
  have d : Seq Γ (EntryCanon.query 62 42 43) := by
    apply Seq.obtainEx (Seq.mp.liftTree pair) _ (fresh (by decide)) (by decide)
    exact Seq.witness 16 (Seq.pair (b.weak.mp Seq.top) Seq.top)
  have a := Seq.gen 43 d.intro (fresh (by decide))
  exact (Seq.gen 42 a (fresh (by decide))).intro.proof

def build : Tree (ex 62 square) := by
  have a : Seq [] (ex 61 (power carrier 61)) :=
    Alpha.convert ((Seq.ax .power).inst carrier (by decide)) (by decide)
  have b : Seq [] (ex 62 (power 61 62)) :=
    Alpha.convert ((Seq.ax .power).inst 61 (by decide)) (by decide)
  have d : Seq [] (ex 62 square) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    let Γ := [power 61 62,power carrier 61]
    have h : Seq Γ (power carrier 61) := Seq.top.weak
    have k : Seq Γ (power 61 62) := Seq.top
    have l := Seq.gen 55 h.spec.second (fresh (by decide))
    have r := Seq.gen 55 k.spec.second (fresh (by decide))
    exact Seq.witness 62 ((Seq.mp.liftTree cells).mp (Seq.pair l r))
  exact d.proof

end LTF.C.Hilbert.ColumnSpace
