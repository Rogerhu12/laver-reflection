import LTF.C.GeometryPrefix

namespace LTF.C.Hilbert.C2.Geometry.Iteration.Prefix
open Formula Ordered
open EntryCanon (query)
open Descent (edge)
open Stage (g elt)
open Statement (inductiveAtZero)
set_option maxRecDepth 8192

private theorem freshPrefix {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha


private def read : Rule qPrefix prefixU := by
  have h : Seq [qPrefix] qPrefix := Seq.top
  let k := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have u : Seq [qPrefix] (iff (query 51 24 26) (edge 51 24 26)) :=
    (((Seq.mp.liftTree k).inst 51 (by decide)).inst 24 (by decide)).inst 26 (by decide)
  have v : Seq [qPrefix] (iff (query 87 24 26) (edge 87 24 26)) :=
    (((Seq.mp.liftTree k).inst 87 (by decide)).inst 24 (by decide)).inst 26 (by decide)
  let p := conj (mem 24 80) (edge 87 24 26)
  have a : Seq [edge 51 24 26,qPrefix] p := by
    have d := h.spec.spec.first.weak.mp (u.second.weak.mp Seq.top)
    exact Seq.pair d.first (v.first.weak.mp d.second)
  have b : Seq [p,qPrefix] (edge 51 24 26) := by
    have c : Seq [p,qPrefix] p := Seq.top
    exact u.first.weak.mp (h.spec.spec.second.weak.mp (Seq.pair c.first (v.second.weak.mp c.second)))
  have m := Seq.gen 26 (Seq.pair a.intro b.intro) (freshPrefix (by decide))
  have r := Seq.gen 24 m (freshPrefix (by decide))
  exact (Alpha.convert r (q:=prefixU) (by decide +kernel)).intro.proof

def build : Tree (ex Right.U prefixU) := by
  let k := Tree.generalize 31 (Tree.generalize 7 IndexCut.derive)
  have p : Seq [] (ex 51 qPrefix) := ((Seq.mp.liftTree k).inst 80 (by decide)).inst 87 (by decide)
  exact Tree.mp (Stage.liftEx 51 read) p.proof

#print axioms build
end LTF.C.Hilbert.C2.Geometry.Iteration.Prefix
