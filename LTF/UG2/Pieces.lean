import LTF.UG2.GeneratorTraces

/-! Restrict an arbitrary trace to a square. The set denoting the new
relation has no members outside the square, including nonpairs. -/
namespace LTF.UG2.Pieces
open LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Height (clean D inSquare cell tests)
open Descent (edge)
open Ordered (op)
open Relation (fresh)

set_option maxRecDepth 4096

private def atValue (d x y : Nat) := conj (conj (mem x d) (mem y d))
  (conj (conj (mem x 121) (mem y 121)) (edge 41 x y))
private def raw := atValue 60
private def visible := atValue D

private def separate : Tree (ex 23 (Relation.separated raw)) := by
  let p := Relation.matrix raw 0
  let t := all p.domain (ex p.subset p.defining)
  have h : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation p))⟩
  exact (Alpha.convert (h.inst 62 (by decide +kernel))
    (q := ex 23 (Relation.separated raw)) (by decide +kernel)).proof

private def collect : Tree (ex 23 (Relation.graph visible)) := by
  have slots : Relation.Slots raw := by constructor <;> rfl
  have b : Seq [] (Relation.bounded raw) := by
    apply Seq.gen 110 _ (fresh (by decide +kernel))
    apply Seq.gen 112 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (Seq.top : Seq [raw 110 112] (raw 110 112)).first
  have h : Seq [] (all 60 (ex 23 (Relation.graph raw))) :=
    ⟨.generalize 60 ((Relation.make slots separate).mp b.proof)⟩
  exact (h.inst D (by decide +kernel)).proof

private def cleanSupport : Rule (Relation.supported visible) (clean 23) := by
  let s := Relation.supported visible
  let q := conj (op 0 15 16) (visible 15 16)
  have h : Seq [mem 0 23,s] s := Seq.top.weak
  have a : Seq [mem 0 23,s] (imp (mem 0 23) (Relation.matrix visible 0)) :=
    h.inst 0 (by decide +kernel)
  have m : Seq [mem 0 23,s] (ex 15 (ex 16 q)) := Alpha.convert (a.mp Seq.top) (by decide +kernel)
  have d : Seq [mem 0 23,s] Height.cut := by
    apply Seq.obtainEx m _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq [q,ex 16 q,mem 0 23,s] q := Seq.top
    exact Seq.witness 15 (Seq.witness 16 (Seq.pair w.second.first
      ((Seq.mp.liftTree GeneratorTraces.intrinsic).mp w.first)))
  exact (Seq.gen 0 d.intro (fresh (by decide +kernel))).intro.proof

private def describe : Rule (Relation.exactGraph visible) (tests D (iff (cell 23)
    (conj (inSquare 121) (cell 41)))) := by
  let s := Relation.exactGraph visible
  have h : Seq [inSquare D,s] s := Seq.top.weak
  have a : Seq [inSquare D,s] (iff (cell 23) (conj (inSquare D) (conj (inSquare 121) (cell 41)))) :=
    (h.inst 15 (by decide +kernel)).inst 16 (by decide +kernel)
  have d := Seq.pair (Seq.intro (a.first.weak.mp Seq.top).second)
    (Seq.intro (a.second.weak.mp (Seq.pair Seq.top.weak Seq.top)))
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def make : Tree (ex 122 (piece 41 121 122)) := by
  have h : Seq [Relation.graph visible] (Relation.graph visible) := Seq.top
  have a := Seq.pair ((Seq.mp.liftTree cleanSupport).mp h.second)
    ((Seq.mp.liftTree describe).mp h.first)
  have d : Seq [] (ex 23 (piece 41 121 23)) := ⟨(Stage.liftEx 23 a.intro.proof).mp collect⟩
  exact (Alpha.convert d (q := ex 122 (piece 41 121 122)) (by decide +kernel)).proof

def universal : Tree (all 41 (all 121 (ex 122 (piece 41 121 122)))) :=
  .generalize 41 (.generalize 121 make)

def unique : Rule (piece 41 121 47) (imp (piece 41 121 48) (eq 47 48)) := by
  let Γ := [piece 41 121 48,piece 41 121 47]
  have a : Seq Γ (piece 41 121 47) := Seq.top.weak
  have b : Seq Γ (piece 41 121 48) := Seq.top
  have d : Seq Γ (tests D (iff (cell 47) (cell 48))) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    let q := conj (inSquare 121) (cell 41)
    have h : Seq (inSquare D::Γ) (iff (cell 47) q) := a.second.spec.spec.weak.mp Seq.top
    have k : Seq (inSquare D::Γ) (iff (cell 48) q) := b.second.spec.spec.weak.mp Seq.top
    exact Seq.pair (Seq.intro (k.second.weak.mp (h.first.weak.mp Seq.top)))
      (Seq.intro (h.second.weak.mp (k.first.weak.mp Seq.top)))
  exact ((((Seq.mp.liftTree PairExt.compare).mp a.first).mp b.first).mp d).intro.intro.proof

end LTF.UG2.Pieces
