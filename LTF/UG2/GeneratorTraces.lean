import LTF.UG2.Relation

/-! G09. The two generator traces are built by the same separation
argument on a double power set. No functionality hypothesis is needed. -/
namespace LTF.UG2.GeneratorTraces
open LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Height (clean describes D inSquare pairAt cell memberOfValue)
open Descent (edge I)
open Ordered (op)
open Restriction (unordered)
open Relation (fresh)

set_option maxRecDepth 4096

private def twice := unordered 8 15 15 10
private def rest := conj (unordered 9 15 16 11) (unordered 0 8 9 12)

private def once : Rule twice (singleton 8 15 10) := by
  have h : Seq [twice] twice := Seq.top
  have e : Seq [mem 10 8,twice] (imp (neg (eq 10 15)) (eq 10 15)) :=
    h.spec.first.weak.mp Seq.top
  have w : Seq [twice] (singleton 8 15 10) := by
    apply Seq.gen 10 _ (fresh (by decide +kernel))
    exact Seq.pair (Seq.intro (Seq.raa (e.weak.mp Seq.top) Seq.top))
      (Seq.intro (h.spec.second.weak.mp (Seq.intro Seq.top.weak)))
  exact w.intro.proof

def intrinsic : Rule (op 0 15 16) (pairAt 0) := by
  have h : Seq [op 0 15 16] (op 0 15 16) := Seq.top
  have e : Seq [op 0 15 16] (ex 8 (ex 9 (conj twice rest))) :=
    Alpha.convert h (by decide +kernel)
  have d : Seq [op 0 15 16] (pairAt 0) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have v : Seq [conj twice rest,ex 9 (conj twice rest),op 0 15 16] (conj twice rest) :=
      Seq.top
    exact Seq.witness 8 (Seq.pair ((Seq.mp.liftTree once).mp v.first)
      (Seq.witness 9 v.second))
  exact d.intro.proof

private def atValue (d x y : Nat) := conj (conj (mem x d) (mem y d))
  (ex 18 (conj (edge 92 x 18) (mem y 18)))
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
      ((Seq.mp.liftTree intrinsic).mp w.first)))
  exact (Seq.gen 0 d.intro (fresh (by decide +kernel))).intro.proof

private def describe : Rule (Relation.exactGraph visible) (describes D 23 92) := by
  let s := Relation.exactGraph visible
  have h : Seq [inSquare D,s] s := Seq.top.weak
  have a : Seq [inSquare D,s] (iff (cell 23) (conj (inSquare D) (memberOfValue 92))) :=
    (h.inst 15 (by decide +kernel)).inst 16 (by decide +kernel)
  have d := Seq.pair (Seq.intro (a.first.weak.mp Seq.top).second)
    (Seq.intro (a.second.weak.mp (Seq.pair Seq.top.weak Seq.top)))
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def trace (t f : Nat) := conj (clean t) (describes D t f)

def make : Tree (all 92 (ex 23 (trace 23 92))) := by
  have h : Seq [Relation.graph visible] (Relation.graph visible) := Seq.top
  have a := Seq.pair ((Seq.mp.liftTree cleanSupport).mp h.second)
    ((Seq.mp.liftTree describe).mp h.first)
  exact Tree.generalize 92 ((Stage.liftEx 23 a.intro.proof).mp collect)

def both : Tree (ex I (ex Stage.g generators)) := by
  have h : Seq [] (all 92 (ex 23 (trace 23 92))) := ⟨make⟩
  have a : Seq [] (ex I (trace I 92)) := Alpha.convert h.spec (by decide +kernel)
  have b : Seq [] (ex Stage.g (trace Stage.g Right.F)) :=
    Alpha.convert (h.inst Right.F (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (ex I (ex Stage.g generators)) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness I (Seq.witness Stage.g (Seq.pair Seq.top.weak Seq.top))
  exact d.proof

end LTF.UG2.GeneratorTraces
