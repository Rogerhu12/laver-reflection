import LTF.UG3.MakeGraph

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (edge R)
open Stage (g elt mul carrier)
open Right (L)

def inputs := conj (elt g) Stage.total
private def resultAt (x y : Nat) := conj (elt 43)
  (conj (mul x y 43) (all 44 (imp (mul x y 44) (eq 43 44))))

private def rowBound : Rule inputs (all 110 (all 111
    (imp (conj (elt 110) (mul g 110 111)) (conj (elt 110) (elt 111))))) := by
  have h : Seq [inputs] inputs := Seq.top
  have t : Seq [inputs] (imp (conj (elt g) (elt 110)) (ex 43 (resultAt g 110))) :=
    (h.second.inst g (by decide)).inst 110 (by decide)
  let p := conj (elt 110) (mul g 110 111)
  have x : Seq [p,inputs] p := Seq.top
  have r : Seq [p,inputs] (conj (elt 110) (elt 111)) := by
    apply Seq.pair x.first
    apply Seq.obtainEx (t.weak.mp (Seq.pair h.first.weak x.first)) _ (fresh (by decide)) (by decide)
    have y : Seq [resultAt g 110,p,inputs] (resultAt g 110) := Seq.top
    have f : Seq [resultAt g 110,p,inputs] (imp (mul g 110 111) (eq 43 111)) :=
      y.second.second.inst 111 (by decide)
    exact eqMove (f.mp x.second.weak) y.first rfl
  exact (Seq.gen 110 (Seq.gen 111 r.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def rowExists : Rule inputs (ex L fullRow) :=
  cut rowBound (Relation.build (conj (elt 110) (mul g 110 111)) carrier carrier L
    (by constructor <;> first | rfl | decide))

def rowFunction : Rule (conj inputs fullRow) (function L) := by
  let p := conj inputs fullRow
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (conj (elt g) (elt 13)) (ex 43 (resultAt g 13))) :=
    (h.first.second.inst g (by decide)).inst 13 (by decide)
  have a : Seq [p] (iff (edge L 13 43) (conj (elt 13) (mul g 13 43))) :=
    (h.second.inst 13 (by decide)).inst 43 (by decide)
  have b : Seq [p] (iff (edge L 13 44) (conj (elt 13) (mul g 13 44))) :=
    (h.second.inst 13 (by decide)).inst 44 (by decide)
  have x : Seq [elt 13,p] (elt 13) := Seq.top
  have u : Seq [elt 13,p] (ex 43 (out L 13)) := by
    apply Seq.obtainEx (t.weak.mp (Seq.pair h.first.first.weak x)) _ (fresh (by decide)) (by decide)
    have y : Seq [resultAt g 13,elt 13,p] (resultAt g 13) := Seq.top
    apply Seq.witness 43
    apply Seq.pair y.first
    apply Seq.pair (a.second.weak.weak.mp (Seq.pair x.weak y.second.first))
    apply Seq.gen 44 _ (fresh (by decide))
    apply Seq.intro
    exact y.second.second.spec.weak.mp (b.first.weak.weak.weak.mp Seq.top).second
  exact (Seq.gen 13 u.intro (fresh (by decide))).intro.proof

def columnFunction : Rule (conj inputs (Stage.column g)) (function R) := by
  let p := conj inputs (Stage.column g)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (imp (conj (elt 13) (elt g)) (ex 43 (resultAt 13 g))) :=
    (h.first.second.inst 13 (by decide)).inst g (by decide)
  have c : Seq [p] (imp (elt 13) (all 43 (iff (edge R 13 43) (mul 13 g 43)))) :=
    h.second.inst 13 (by decide)
  have x : Seq [elt 13,p] (elt 13) := Seq.top
  have a := c.weak.mp x
  have b : Seq [elt 13,p] (iff (edge R 13 44) (mul 13 g 44)) := a.inst 44 (by decide)
  have u : Seq [elt 13,p] (ex 43 (out R 13)) := by
    apply Seq.obtainEx (t.weak.mp (Seq.pair x h.first.first.weak)) _ (fresh (by decide)) (by decide)
    have y : Seq [resultAt 13 g,elt 13,p] (resultAt 13 g) := Seq.top
    apply Seq.witness 43
    apply Seq.pair y.first
    apply Seq.pair (a.spec.second.weak.mp y.second.first)
    apply Seq.gen 44 _ (fresh (by decide))
    apply Seq.intro
    exact y.second.second.spec.weak.mp (b.first.weak.weak.mp Seq.top)
  exact (Seq.gen 13 u.intro (fresh (by decide))).intro.proof

end LTF.UG3.Iterate
