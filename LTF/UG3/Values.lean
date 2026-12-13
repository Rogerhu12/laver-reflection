import LTF.UG3.Filter

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge X)
open Stage (elt)
open Orbit (Q)

private def hit (x : Nat) := ex 14 (edge Q 14 x)
private def graphCut := all 0 (iff (mem 0 X) (conj (elt 0) (hit 0)))

private def separate : Tree (ex X graphCut) := by
  let p := hit 0
  let s := all p.domain (ex p.subset p.defining)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have e : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset)
      (conj (elt 0) (hit 0))))) := d.inst Stage.carrier (by decide)
  have u : Seq [] (ex X graphCut) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    apply Seq.deny Seq.top.weak
    exact (Seq.top (p := all X (neg graphCut))).inst p.subset (by decide)
  exact u.proof

private def read : Rule (typed Q) (imp graphCut Orbit.values) := by
  let Γ := [graphCut,typed Q]
  have a : Seq Γ graphCut := Seq.top
  have b : Seq Γ (typed Q) := Seq.top.weak
  have u : Seq Γ (iff (mem 3 X) (conj (elt 3) (hit 3))) := a.inst 3 (by decide)
  have t : Seq Γ (imp (edge Q 0 3) (conj (natAt 0) (elt 3))) :=
    (b.inst 0 (by decide)).inst 3 (by decide)
  have f : Seq (mem 3 X::Γ) (ex 0 (edge Q 0 3)) := by
    apply Seq.obtainEx (u.first.weak.mp (Seq.top (p := mem 3 X))).second _ (fresh (by decide)) (by decide)
    apply Seq.deny (Seq.top (p := edge Q 14 3)).weak
    exact (Seq.top (p := all 0 (neg (edge Q 0 3)))).inst 14 (by decide)
  have r : Seq (ex 0 (edge Q 0 3)::Γ) (mem 3 X) := by
    apply Seq.obtainEx (Seq.top (p := ex 0 (edge Q 0 3))) _ (fresh (by decide)) (by decide)
    have x : Seq (edge Q 0 3::ex 0 (edge Q 0 3)::Γ) (edge Q 0 3) := Seq.top
    apply u.second.weak.weak.mp
    apply Seq.pair (t.weak.weak.mp x).second
    apply Seq.deny x.weak
    exact (Seq.top (p := all 14 (neg (edge Q 14 3)))).inst 0 (by decide)
  exact (Seq.gen 3 (Seq.pair f.intro r.intro) (fresh (by decide))).intro.intro.proof

def rangeExists : Rule (typed Q) (ex X Orbit.values) := by
  have t : Seq [typed Q] (typed Q) := Seq.top
  have r : Seq [typed Q] (ex X Orbit.values) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide)) (by decide)
    exact Seq.witness X (((Seq.mp.liftTree read).mp t.weak).mp Seq.top)
  exact r.intro.proof

end LTF.UG3.Iterate
