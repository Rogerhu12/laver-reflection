import LTF.C.IntrinsicProduct

/-!
# Recovering the multiplication equation from a graph of rows

The header quantifiers have slots 45 and 46. The two inner row binders
must keep their own slots 47 and 48. Slot 62 holds an intermediate row
when using either graph law. Only the final multiplication formula uses
slot 19 for that row.
-/
namespace LTF.C.Hilbert.RowEquation
open Formula
open Descent (edge)
open Stage (table elt)

def entry (x y z : Nat) := conj (conj (elt y) (elt z)) (IntrinsicProduct.mul x y z)
def row (x r : Nat) := all 47 (all 48 (iff (edge r 47 48) (entry x 47 48)))
def header (x r : Nat) := conj (conj (elt x) (mem r 41)) (row x r)
def law := all 45 (all 46 (iff (edge table 45 46) (header 45 46)))
def rows := all 3 (ex 62 (conj (mem 62 41) (row 3 62)))
def result := all 3 (all 49 (all 34
  (iff (Stage.mul 3 49 34) (conj (elt 3) (entry 3 49 34)))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def atHeader : Tree (imp law (iff (edge table 3 62) (header 3 62))) := by
  have h : Seq [law] law := Seq.top
  have a : Seq [law] (iff (edge table 3 62) (header 3 62)) :=
    (h.inst 3 (by decide +kernel)).inst 62 (by decide +kernel)
  exact a.intro.proof

private def atRow : Tree (imp (row 3 62) (iff (edge 62 49 34) (entry 3 49 34))) := by
  have h : Seq [row 3 62] (row 3 62) := Seq.top
  have a : Seq [row 3 62] (iff (edge 62 49 34) (entry 3 49 34)) :=
    (h.inst 49 (by decide +kernel)).inst 34 (by decide +kernel)
  exact a.intro.proof

private def path := conj (edge table 3 62) (edge 62 49 34)
private def value := conj (elt 3) (entry 3 49 34)

private def read : Seq [Stage.mul 3 49 34,law] value := by
  let Γ := [Stage.mul 3 49 34,law]
  have h : Seq Γ law := Seq.top.weak
  have p : Seq Γ (ex 62 path) :=
    (Seq.mp.liftTree (Alpha.sound 2 (Stage.mul 3 49 34) (ex 62 path) (by decide))).mp
      Seq.top
  apply Seq.obtainEx p _ (fresh (by decide +kernel)) (by decide +kernel)
  have z : Seq (path::Γ) path := Seq.top
  have a := ((Seq.mp.liftTree atHeader).mp h.weak).first.mp z.first
  have b := ((Seq.mp.liftTree atRow).mp a.second).first.mp z.second
  exact Seq.pair a.first.first b

private def write : Seq [value,rows,law] (Stage.mul 3 49 34) := by
  let Γ := [value,rows,law]
  have v : Seq Γ value := Seq.top
  have r : Seq Γ rows := Seq.top.weak
  have h : Seq Γ law := Seq.top.weak.weak
  apply Seq.obtainEx r.spec _ (fresh (by decide +kernel)) (by decide)
  let u := conj (mem 62 41) (row 3 62)
  have z : Seq (u::Γ) u := Seq.top
  have a := ((Seq.mp.liftTree atHeader).mp h.weak).second.mp
    (Seq.pair (Seq.pair v.first.weak z.first) z.second)
  have b := ((Seq.mp.liftTree atRow).mp z.second).second.mp v.second.weak
  have w := Seq.witness 62 (Seq.pair a b)
  exact (Seq.mp.liftTree
    (Alpha.sound 2 (ex 62 path) (Stage.mul 3 49 34) (by decide))).mp w

def derive : Tree (imp law (imp rows result)) := by
  have h : Seq [rows,law] (iff (Stage.mul 3 49 34) value) :=
    Seq.pair read.intro.weak write.intro
  have a := Seq.gen 34 h (fresh (by decide +kernel))
  have b := Seq.gen 49 a (fresh (by decide +kernel))
  exact (Seq.gen 3 b (fresh (by decide +kernel))).intro.intro.proof

def tape : Checked (imp law (imp rows result)) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.RowEquation
