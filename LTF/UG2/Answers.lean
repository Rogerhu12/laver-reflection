import LTF.UG2.Separate
import LTF.UG2.GeneratorTraces

/-! G14a. Form a clean answer to the actual query, without yet assigning
it a representative. This construction does not assume the existence
of a height for the output or an interpolating map. -/
namespace LTF.UG2.Answers
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (acts query law)
open Height (D clean inSquare pairAt cell tests)
open Stage (mul elt)
open Ordered (op)
open Relation (fresh)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def relation (d x y : Nat) := conj (conj (mem x d) (mem y d))
  (((query 116 117).change 15 x).change 16 y)

private def raw := relation 60
private def visible := relation D

private def separateAnswers : Tree (ex 23 (Relation.separated raw)) := by
  let f := Separate.test (Relation.matrix raw 0) 62 23
  have a : Seq [f] f := Seq.top
  have q : Seq [f] (iff (mem 16 23)
      (conj (mem 16 62) (Relation.matrix raw 16))) := a.inst 16 (by decide)
  have d := (Seq.gen 16 q (fresh (by decide))).intro.proof
  exact (Stage.liftEx 23 d).mp (Separate.matrixSep raw (by decide))

private def collect : Tree (ex 23 (Relation.graph visible)) := by
  have slots : Relation.Slots raw := by constructor <;> rfl
  have b : Seq [] (Relation.bounded raw) := by
    apply Seq.gen 110 _ (fresh (by decide))
    apply Seq.gen 112 _ (fresh (by decide))
    apply Seq.intro
    exact (Seq.top : Seq [raw 110 112] (raw 110 112)).first
  have h : Seq [] (all 60 (ex 23 (Relation.graph raw))) :=
    ⟨.generalize 60 ((Relation.make slots separateAnswers).mp b.proof)⟩
  exact (h.inst D (by decide)).proof

private def support := all 16 (imp (mem 16 23) (ex 114 (ex 115
    (conj (op 16 114 115) (conj (mem 114 D) (mem 115 D))))))

private def simple : Rule (Relation.supported visible) support := by
  let p := Relation.body visible 16 114 115
  have h : Seq [p] p := Seq.top
  have f := (Seq.pair h.first h.second.first).intro.proof
  exact underAll 16 (underImp (mem 16 23) (Stage.liftEx 114 (Stage.liftEx 115 f)))

private def bounded : Rule support (clean 23) := by
  let q := conj (op 0 15 16) (inSquare D)
  have h : Seq [mem 0 23,support] support := Seq.top.weak
  have a : Seq [mem 0 23,support] (imp (mem 0 23) (ex 114 (ex 115
      (conj (op 0 114 115) (conj (mem 114 D) (mem 115 D)))))) := h.inst 0 (by decide)
  have m : Seq [mem 0 23,support] (ex 15 (ex 16 q)) := Alpha.convert (a.mp Seq.top) (by decide)
  have d : Seq [mem 0 23,support] Height.cut := by
    apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have w : Seq [q,ex 16 q,mem 0 23,support] q := Seq.top
    exact Seq.witness 15 (Seq.witness 16 (Seq.pair w.second
      ((Seq.mp.liftTree GeneratorTraces.intrinsic).mp w.first)))
  exact (Seq.gen 0 d.intro (fresh (by decide))).intro.proof

private def read : Rule (Relation.exactGraph visible)
    (tests D (iff (cell 23) (query 116 117))) := by
  let s := Relation.exactGraph visible
  have h : Seq [inSquare D,s] s := Seq.top.weak
  have a : Seq [inSquare D,s] (iff (cell 23) (conj (inSquare D) (query 116 117))) :=
    (h.inst 15 (by decide)).inst 16 (by decide)
  have d := Seq.pair (Seq.intro (a.first.weak.mp Seq.top).second)
    (Seq.intro (a.second.weak.mp (Seq.pair Seq.top.weak Seq.top)))
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def one : Tree (ex 112 (acts 116 117 112)) := by
  let p := Relation.graph visible
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (acts 116 117 23) := Seq.pair
    ((Seq.mp.liftTree (cut simple bounded)).mp h.second) ((Seq.mp.liftTree read).mp h.first)
  let n := all 112 (neg (acts 116 117 112))
  have v : Seq [n,p] n := Seq.top
  have r : Seq [p] (ex 112 (acts 116 117 112)) := Seq.deny d.weak (v.inst 23 (by decide))
  exact (Seq.obtainEx (Seq.mp.liftTree collect) r (fresh (by decide)) (by decide)).proof

def answer : Tree (all 110 (all 111 (ex 112 (acts 110 111 112)))) := by
  have s : Seq [] (ex 112 (acts 110 111 112)) :=
    ((Seq.mp.liftTree (.generalize 116 (.generalize 117 one))).inst 110 (by decide)).inst
      111 (by decide)
  exact Tree.generalize 110 (Tree.generalize 111 s.proof)

def existsCell : Rule law (all 110 (all 111 (imp (conj (elt 110) (elt 111))
    (ex 112 (mul 110 111 112))))) := by
  let Γ := [conj (elt 110) (elt 111),law]
  have h : Seq Γ law := Seq.top.weak
  have d := (h.spec.spec.mp Seq.top).spec.second
  have x : Seq Γ (ex 112 (acts 110 111 112)) := Seq.mp.liftTree answer.specSelf.specSelf
  have u : Seq Γ (ex 112 (mul 110 111 112)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    exact Seq.witness 112 (d.weak.mp Seq.top)
  exact (Seq.gen 110 (Seq.gen 111 u.intro (fresh (by decide))) (fresh (by decide))).intro.proof

end LTF.UG2.Answers
