import LTF.C.GeometryCommon

/-! Pull the two edges back to the original embedding. The rank of the
cut proves that the segment itself is in D, and the domain of the
restricted embedding handles the argument. No segment or orbit graph
is required in the remaining transfer tests. -/
namespace LTF.C.Hilbert.C2.Geometry.FirstDiagonal
open Formula
open Height (D)
open IdentityDiagonal (rankData)
open Descent (edge)
open Right (F earlier)
open Diagonal (imageOfSeg)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def point := conj (imp (edge 32 14 14) (edge 33 16 16))
  (imp (earlier 32 14) (earlier 33 16))
def tests := all 14 (all 16 (all 32 (all 33
  (imp (edge 86 14 16) (imp (edge 86 32 33) point)))))
private def data := conj tests (conj restricts (conj rankData cutsLaw))

private def applyAt : Rule data Diagonal.transport := by
  let Γ := [imageOfSeg,edge F 14 16,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have a : Seq Γ (edge F 14 16) := Seq.top.weak
  have b : Seq Γ imageOfSeg := Seq.top
  have r := h.second.first
  have k := h.second.second
  have m := ((Seq.mp.liftTree inputInD).mp ((Seq.mp.liftTree restrictedGraph).mp r)).mp a
  have p := ((Seq.mp.liftTree segPiece).mp k.second).mp b.first
  have s := ((Seq.mp.liftTree pieceSmall).mp k.first).mp p
  have x : Seq Γ (iff (edge F 14 16) (edge 86 14 16)) :=
    ((r.second.inst 14 (by decide)).mp m).inst 16 (by decide)
  have y : Seq Γ (iff (edge F 32 33) (edge 86 32 33)) :=
    ((r.second.inst 32 (by decide)).mp s).inst 33 (by decide)
  have e := (h.first.spec.spec.spec.spec.mp (x.first.mp a)).mp (y.first.mp b.second)
  have u := Seq.gen 33 e.intro (fresh (by decide +kernel))
  have v := Seq.gen 32 u (fresh (by decide +kernel))
  have w := Seq.gen 31 v (fresh (by decide +kernel))
  have d := Seq.gen 16 w.intro (fresh (by decide +kernel))
  have g := Seq.gen 14 d (fresh (by decide +kernel))
  exact (Seq.gen 13 g (fresh (by decide +kernel))).intro.proof

def derive (t : Rule seed tests) : Rule system Diagonal.transport := by
  have h : Seq [system] system := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first.first
  have a := (Seq.mp.liftTree rank).mp c
  have b : Seq [system] restricted := c.first.first.first
  have p := (Seq.mp.liftTree t).mp b.first.first
  have d : Seq [system] data := Seq.pair p (Seq.pair b.second.second (Seq.pair a h.second.second))
  exact ((Seq.mp.liftTree applyAt).mp d).intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.C2.Geometry.FirstDiagonal
