/- Adapted for the G14 column construction from LTF/UG3/Falls.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.ReadGraph
import LTF.UG2.Column.History

/-! The source history implies a rank decrease at every member of a
recorded set. Express this decrease entirely inside the rank model. -/
namespace LTF.UG2.Column.Projection
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Height (D)
open RankRule (sub)
open Descent (edge)
open Relative (included)
set_option maxRecDepth 8192

def below (r g k c x : Nat) := conj (reads r g k c) (included r x c)
def previous (r g j x : Nat) := within r 68 (conj (mem 68 j)
  (within r 69 (below r g 68 69 x)))
def falls (r g : Nat) := all 64 (imp (mem 64 r)
  (all 65 (imp (mem 65 r) (imp (reads r g 64 65)
    (all 67 (imp (mem 67 r) (imp (mem 67 65) (previous r g 64 67))))))))
def record (r g i v : Nat) := conj (reads r g i v) (falls r g)

private def entry := conj (mem 68 64) (conj (edge 66 68 69) (sub 67 69))

private def descend : Rule prepared (imp (mem 67 D) (imp entry (previous D 66 64 67))) := by
  let Γ := [entry,mem 67 D,prepared]
  have h : Seq Γ prepared := Seq.top.weak.weak
  have x : Seq Γ entry := Seq.top
  have a : Seq Γ (imp (edge 66 68 69) (reads D 66 68 69)) :=
    (((Seq.mp.liftTree forward).mp h).inst 68 (by decide)).inst 69 (by decide)
  have b : Seq Γ (imp (reads D 66 68 69)
      (conj (mem 68 D) (conj (mem 69 D) (edge 66 68 69)))) :=
    (((Seq.mp.liftTree reverse).mp h).inst 68 (by decide)).inst 69 (by decide)
  have t : Seq Γ (Endpoint.trans D) := Alpha.convert h.first (by decide)
  have s : Seq Γ (imp (Endpoint.trans D) (imp (mem 67 D)
      (iff (sub 67 69) (included D 67 69)))) :=
    (((Seq.mp.liftTree Relative.subTest).inst D (by decide)).inst 67 (by decide)).inst 69
      (by decide)
  have y := ((s.mp t).mp Seq.top.weak).first.mp x.second.second
  have u := a.mp x.second.first
  have v := b.mp u
  have m := pack 68 v.first (Seq.pair x.first (pack 69 v.second.first (Seq.pair u y)))
  exact m.intro.intro.intro.proof

private def forEntries : Rule prepared (imp History.descent (falls D 66)) := by
  let Γ := [mem 67 65,mem 67 D,reads D 66 64 65,mem 65 D,mem 64 D,History.descent,prepared]
  have h : Seq Γ prepared := Seq.top.weak.weak.weak.weak.weak.weak
  have d : Seq Γ History.descent := Seq.top.weak.weak.weak.weak.weak
  have a : Seq Γ (reads D 66 64 65) := Seq.top.weak.weak
  have e := (((Seq.mp.liftTree reverse).mp h).spec.spec.mp a).second.second
  have b := ((Seq.mp.liftTree descend).mp h).mp Seq.top.weak
  have t : Seq Γ (ex 68 (ex 69 entry)) := (d.spec.spec.mp e).spec.mp Seq.top
  have u : Seq Γ (previous D 66 64 67) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact b.weak.weak.mp Seq.top
  have v := Seq.gen 67 u.intro.intro (fresh (by decide))
  have w := Seq.gen 65 v.intro.intro (fresh (by decide))
  exact (Seq.gen 64 w.intro (fresh (by decide))).intro.intro.proof

def source : Rule (conj (Endpoint.trans D) History.graph)
    (conj (conj (mem 66 D) (conj (mem 61 D) (mem 62 D))) (record D 66 61 62)) := by
  let p := conj (Endpoint.trans D) History.graph
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (transitive D) := Alpha.convert h.first (by decide)
  have a : Seq [p] prepared := Seq.pair t (Seq.pair h.second.first h.second.second.first)
  have x : Seq [p] (imp (edge 66 61 62) (reads D 66 61 62)) :=
    (((Seq.mp.liftTree forward).mp a).inst 61 (by decide)).inst 62 (by decide)
  have y : Seq [p] (imp (reads D 66 61 62)
      (conj (mem 61 D) (conj (mem 62 D) (edge 66 61 62)))) :=
    (((Seq.mp.liftTree reverse).mp a).inst 61 (by decide)).inst 62 (by decide)
  have r := x.mp h.second.second.second.first
  have m := y.mp r
  have d := ((Seq.mp.liftTree forEntries).mp a).mp h.second.second.second.second
  exact (Seq.pair (Seq.pair h.second.first (Seq.pair m.first m.second.first))
    (Seq.pair r d)).intro.proof

end LTF.UG2.Column.Projection
