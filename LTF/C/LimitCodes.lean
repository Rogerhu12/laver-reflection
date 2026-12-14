import LTF.C.Three
import LTF.C.Connective
import LTF.C.Witness

/-! A single finite block of codes over three internal names.
60 tests y ∈ x, 65 tests y ∈ z ∈ x, and 69 tests y ∈ x with
no z strictly between them. We will use these as matrices of
existential tests at the same transported tuple. -/
namespace LTF.C.Hilbert.C2.LimitCodes
open Formula Ordered EntryCanon
open Geometry (Rule)
open SyntaxTags (label)
set_option maxRecDepth 8192

def atomic (a b c : Nat) := ex 13 (conj (op 13 a b) (ex 14 (conj
  (neg (all 0 (imp (vacuous 0) (neg (succAt 0 14))))) (op c 14 13))))
def no (a c : Nat) := ex 15 (conj (label 2) (op c 15 a))
def arrow (a b c : Nat) := ex 14 (conj (op 14 a b) (ex 15 (conj (label 3) (op c 15 14))))
def every (a b c : Nat) := ex 14 (conj (op 14 a b) (ex 15 (conj (label 4) (op c 15 14))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def pairs : Seq [] (all 31 (all 32 (ex 30 (op 30 31 32)))) :=
  ⟨.generalize 31 (.generalize 32 SlotPair.pair)⟩

private def atom : Tree (ex 33 (atomic 31 32 33)) := by
  have a : Seq [] (ex 13 (op 13 31 32)) := Alpha.convert pairs.spec.spec (by decide)
  have b : Seq [] (ex 14 (neg (all 0 (imp (vacuous 0) (neg (succAt 0 14)))))) :=
    Alpha.convert (Seq.mp.liftTree (SyntaxTags.labelExists 1)) (by decide +kernel)
  have c : Seq [] (ex 33 (op 33 14 13)) :=
    Alpha.convert ((pairs.inst 14 (by decide)).inst 13 (by decide)) (by decide)
  have r : Seq [] (ex 33 (atomic 31 32 33)) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx c.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 33 (Seq.witness 13 (Seq.pair Seq.top.weak.weak
      (Seq.witness 14 (Seq.pair Seq.top.weak Seq.top))))
  exact r.proof

private def make60 : Tree (ex 60 (atomic 21 20 60)) := by
  let r := Tree.generalize 31 (Tree.generalize 32 atom)
  have h : Seq [] (ex 33 (atomic 21 20 33)) :=
    (((Seq.mp.liftTree r).inst 21 (by decide +kernel)).inst 20 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 60 (atomic 21 20 60)) (by decide +kernel)).proof

private def make61 : Tree (ex 61 (atomic 21 23 61)) := by
  let r := Tree.generalize 31 (Tree.generalize 32 atom)
  have h : Seq [] (ex 33 (atomic 21 23 33)) :=
    (((Seq.mp.liftTree r).inst 21 (by decide +kernel)).inst 23 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 61 (atomic 21 23 61)) (by decide +kernel)).proof

private def make62 : Tree (ex 62 (atomic 23 20 62)) := by
  let r := Tree.generalize 31 (Tree.generalize 32 atom)
  have h : Seq [] (ex 33 (atomic 23 20 33)) :=
    (((Seq.mp.liftTree r).inst 23 (by decide +kernel)).inst 20 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 62 (atomic 23 20 62)) (by decide +kernel)).proof

private def make63 : Tree (ex 63 (no 62 63)) := by
  let r := Tree.generalize 31 SyntaxTags.negExists
  have h : Seq [] (ex 32 (no 62 32)) :=
    ((Seq.mp.liftTree r).inst 62 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 63 (no 62 63)) (by decide +kernel)).proof

private def make64 : Tree (ex 64 (arrow 61 63 64)) := by
  let r := Tree.generalize 31 (Tree.generalize 32 Connective.impExists)
  have h : Seq [] (ex 33 (arrow 61 63 33)) :=
    (((Seq.mp.liftTree r).inst 61 (by decide +kernel)).inst 63 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 64 (arrow 61 63 64)) (by decide +kernel)).proof

private def make65 : Tree (ex 65 (no 64 65)) := by
  let r := Tree.generalize 31 SyntaxTags.negExists
  have h : Seq [] (ex 32 (no 64 32)) :=
    ((Seq.mp.liftTree r).inst 64 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 65 (no 64 65)) (by decide +kernel)).proof

private def make66 : Tree (ex 66 (every 23 64 66)) := by
  let r := Tree.generalize 30 (Tree.generalize 32 SyntaxTags.allExists)
  have h : Seq [] (ex 33 (every 23 64 33)) :=
    (((Seq.mp.liftTree r).inst 23 (by decide +kernel)).inst 64 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 66 (every 23 64 66)) (by decide +kernel)).proof

private def make67 : Tree (ex 67 (no 66 67)) := by
  let r := Tree.generalize 31 SyntaxTags.negExists
  have h : Seq [] (ex 32 (no 66 32)) :=
    ((Seq.mp.liftTree r).inst 66 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 67 (no 66 67)) (by decide +kernel)).proof

private def make68 : Tree (ex 68 (arrow 60 67 68)) := by
  let r := Tree.generalize 31 (Tree.generalize 32 Connective.impExists)
  have h : Seq [] (ex 33 (arrow 60 67 33)) :=
    (((Seq.mp.liftTree r).inst 60 (by decide +kernel)).inst 67 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 68 (arrow 60 67 68)) (by decide +kernel)).proof

private def make69 : Tree (ex 69 (no 68 69)) := by
  let r := Tree.generalize 31 SyntaxTags.negExists
  have h : Seq [] (ex 32 (no 68 32)) :=
    ((Seq.mp.liftTree r).inst 68 (by decide +kernel))
  exact (Alpha.convert h (q:=ex 69 (no 68 69)) (by decide +kernel)).proof

def names := [60,61,62,63,64,65,66,67,68,69]
def codes := (conj (atomic 21 20 60)
    (conj (atomic 21 23 61)
    (conj (atomic 23 20 62)
    (conj (no 62 63)
    (conj (arrow 61 63 64)
    (conj (no 64 65)
    (conj (every 23 64 66)
    (conj (no 66 67)
    (conj (arrow 60 67 68)
    (no 68 69))))))))))

private def ctx := [no 68 69,
  arrow 60 67 68,
  no 66 67,
  every 23 64 66,
  no 64 65,
  arrow 61 63 64,
  no 62 63,
  atomic 23 20 62,
  atomic 21 23 61,
  atomic 21 20 60]

private def allSet : Seq ctx (Height.block names codes) := by
  have w : Seq ctx codes :=
    (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak.weak
      (Seq.pair Seq.top.weak.weak.weak
      (Seq.pair Seq.top.weak.weak
      (Seq.pair Seq.top.weak
      Seq.top)))))))))
  exact (Seq.witness 60 (Seq.witness 61 (Seq.witness 62 (Seq.witness 63 (Seq.witness 64 (Seq.witness 65 (Seq.witness 66 (Seq.witness 67 (Seq.witness 68 (Seq.witness 69 w))))))))))

def create : Tree (Height.block names codes) := by
  have d : Seq [] (Height.block names codes) := by
    apply Seq.obtainEx (Seq.mp.liftTree make60) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make61) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make62) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make63) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make64) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make65) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make66) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make67) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make68) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make69) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact allSet
  exact d.proof

#print axioms create
end LTF.C.Hilbert.C2.LimitCodes
