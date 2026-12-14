import LTF.UG2.TransferCell

/-! A query is independent of the rank piece used to read it, once the
left trace preserves agreement at each common smaller level. -/
namespace LTF.UG2.Focus
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)
open TransferCell (probe same atLevel flip)

set_option maxRecDepth 8192

def sub (v w : Nat) := all 84 (imp (mem 84 v) (mem 84 w))
def common (x v : Nat) := conj (inSquare v)
  (conj (sub v D) (conj (sub v 121) (conj (sub v 60) (atLevel v D x))))

private def lower : Rule (conj (sub 80 121) (inSquare 80)) (inSquare 121) := by
  let p := conj (sub 80 121) (inSquare 80)
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (imp (mem 15 80) (mem 15 121)) := h.first.inst 15 (by decide +kernel)
  have v : Seq [p] (imp (mem 16 80) (mem 16 121)) := h.first.inst 16 (by decide +kernel)
  exact (Seq.pair (u.mp h.second.first) (v.mp h.second.second)).intro.proof

private def lowerAt : Tree (all 121 (imp (conj (sub 80 121) (inSquare 80)) (inSquare 121))) :=
  .generalize 121 lower

private def bounds := conj (sub 80 D) (conj (sub 80 121) (sub 80 60))
private def agree : Rule (conj bounds (conj (piece 46 121 122) (piece 46 60 64)))
    (same 80 122 64) := by
  let p := conj bounds (conj (piece 46 121 122) (piece 46 60 64))
  have h : Seq [inSquare 80,p] p := Seq.top.weak
  have w : Seq [inSquare 80,p] (inSquare 80) := Seq.top
  have d : Seq [inSquare 80,p] (imp (conj (sub 80 D) (inSquare 80)) (inSquare D)) :=
    (Seq.mp.liftTree lowerAt).inst D (by decide +kernel)
  have a : Seq [inSquare 80,p] (imp (conj (sub 80 60) (inSquare 80)) (inSquare 60)) :=
    (Seq.mp.liftTree lowerAt).inst 60 (by decide +kernel)
  have i := d.mp (Seq.pair h.first.first w)
  have j := (Seq.mp.liftTree lower).mp (Seq.pair h.first.second.first w)
  have k := a.mp (Seq.pair h.first.second.second w)
  have b := h.second.first.second.spec.spec.mp i
  have c := h.second.second.second.spec.spec.mp i
  have e := Seq.pair
    (Seq.intro (c.second.weak.mp (Seq.pair k.weak (b.first.weak.mp Seq.top).second)))
    (Seq.intro (b.second.weak.mp (Seq.pair j.weak (c.first.weak.mp Seq.top).second)))
  exact (Seq.gen 15 (Seq.gen 16 e.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def matching (x y : Nat) := all 121 (all 122 (imp (pieceAt y 121 122)
  (imp (inSquare 121) (conj (mem 122 D) (ex 80 (common x 80))))))
def source (x y t : Nat) := conj (pieceAt y 60 t)
  (conj (inSquare 60) (conj (mem t D) (matching x y)))

private def isolate : Rule (pieceAt 46 121 122) (piece 46 121 122) :=
  forgetOne 128 (by decide +kernel)
    (Seq.top (Γ := []) (p := conj (layer 128 121) (piece 46 121 122))).second.intro.proof

private def isolateOther : Rule (pieceAt 46 60 64) (piece 46 60 64) :=
  forgetOne 128 (by decide +kernel)
    (Seq.top (Γ := []) (p := conj (layer 128 60) (piece 46 60 64))).second.intro.proof

private def candidate := conj (pieceAt 46 121 122) (conj (inSquare 121)
  (conj (Lift.ordered 123 15 16) (edge 41 122 123)))

private def useCommon : Seq [common 41 80,candidate,source 41 46 64] (probe 41 64) := by
  let Γ := [common 41 80,candidate,source 41 46 64]
  have h : Seq Γ (common 41 80) := Seq.top
  have a : Seq Γ candidate := Seq.top.weak
  have b : Seq Γ (source 41 46 64) := Seq.top.weak.weak
  have u := h.second.second.second
  have v : Seq Γ bounds :=
    Seq.pair h.second.first (Seq.pair h.second.second.first u.first)
  have r := (Seq.mp.liftTree isolate).mp a.first
  have s := (Seq.mp.liftTree isolateOther).mp b.first
  have k := (Seq.mp.liftTree agree).mp (Seq.pair v (Seq.pair r s))
  have e : Seq Γ (imp (conj (mem 122 D) (mem 64 D))
      (imp (same 80 122 64) (tests 80 (iff (probe 41 122) (probe 41 64))))) :=
    (u.second.inst 122 (by decide +kernel)).inst 64 (by decide +kernel)
  have w := ((b.second.second.second.spec.spec.mp a.first).mp a.second.first).first
  have g := ((e.mp (Seq.pair w b.second.second.first)).mp k).spec.spec.mp h.first
  have z : Seq Γ (probe 41 122) :=
    Alpha.convert (Seq.witness 123 a.second.second) (by decide +kernel)
  exact g.first.mp z

private def forward : Rule (source 41 46 64) (imp (query 41 46) (probe 41 64)) := by
  let p := source 41 46 64
  have a : Seq [candidate,p] candidate := Seq.top
  have b : Seq [candidate,p] p := Seq.top.weak
  have k := ((b.second.second.second.spec.spec.mp a.first).mp a.second.first).second
  have d := Seq.obtainEx k useCommon (fresh (by decide +kernel)) (by decide +kernel)
  exact (Height.unpack [121,122,123] d (by decide +kernel)).intro.intro.proof

private def place {i : Nat} {p : Formula} {Γ : List Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have z : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (z.inst v ok)

private def backward : Rule (source 41 46 64) (imp (probe 41 64) (query 41 46)) := by
  let p := source 41 46 64
  have h : Seq [probe 41 64,p] p := Seq.top.weak
  have q : Seq [probe 41 64,p] (ex 123 (conj (Lift.ordered 123 15 16) (edge 41 64 123))) :=
    Alpha.convert (Seq.top : Seq [probe 41 64,p] (probe 41 64)) (by decide +kernel)
  have d : Seq [probe 41 64,p] (query 41 46) := by
    apply Seq.obtainEx q _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [conj (Lift.ordered 123 15 16) (edge 41 64 123),probe 41 64,p]
    have v : Seq Γ (conj (Lift.ordered 123 15 16) (edge 41 64 123)) := Seq.top
    apply place 60 _ (by decide +kernel)
    apply place 64 _ (by decide +kernel)
    exact Seq.witness 123 (Seq.pair h.first.weak (Seq.pair h.second.first.weak v))
  exact d.intro.intro.proof

def left : Rule (source 41 46 64) (iff (query 41 46) (probe 41 64)) :=
  both forward backward

def right : Rule (source 44 45 63) (iff (query 44 45) (probe 44 63)) := by
  have h : Seq [] (all 41 (all 46 (all 64
      (imp (source 41 46 64) (iff (query 41 46) (probe 41 64)))))) :=
    ⟨.generalize 41 (.generalize 46 (.generalize 64 left))⟩
  exact (((h.inst 44 (by decide +kernel)).inst 45 (by decide +kernel)).inst 63 (by decide +kernel)).proof

end LTF.UG2.Focus
