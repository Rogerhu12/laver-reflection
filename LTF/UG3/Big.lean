import LTF.UG3.Box
import LTF.UG3.Pool

/-! Visibility on the large square. Only the empty set and atomic
membership are transported through K. The two other tests are
transitivity of the image level and transport of the support bound. -/
namespace LTF.UG3.Big
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D K V F pool)
open Descent (edge)
set_option maxRecDepth 8192

def preservesEmpty := all 16 (all 123 (imp (mem 16 D) (imp (edge K 16 123)
  (imp (vacuous 16) (vacuous 123)))))
def preservesMember := all 16 (all 122 (all 123 (imp (conj (mem 16 D) (mem 122 D))
  (imp (edge K 16 16) (imp (edge K 122 123) (imp (mem 16 122) (mem 16 123)))))))
def tests := conj (transitive 119) (conj (imp (support 118 117) (support Height.B 119))
  (conj preservesEmpty preservesMember))

private def total := all 122 (imp (mem 122 D) (ex 123 (edge K 122 123)))
private def totalK : Rule (conj poolLaw (mem K pool)) total := by
  have t : Seq [] (imp (conj poolLaw (mem K pool)) total) :=
    (Seq.mp.liftTree (.generalize F Square.totalF)).inst K (by decide)
  exact t.proof

private def fixed : Rule (conj total preservesEmpty) (imp bounds (edge K 16 16)) := by
  let p := conj total preservesEmpty
  let Γ := [bounds,p]
  have h : Seq Γ p := Seq.top.weak
  have b : Seq Γ bounds := Seq.top
  have a : Seq Γ (imp (mem 16 D) (ex 123 (edge K 16 123))) := h.first.inst 16 (by decide)
  have k : Seq Γ (imp (vacuous 123) (imp (vacuous 16) (eq 123 16))) :=
    ((Seq.mp.liftTree (.generalize 8 (.generalize 4 emptyUnique))).inst 123
      (by decide)).inst 16 (by decide)
  have y : Seq Γ (edge K 16 16) := by
    apply Seq.obtainEx (a.mp b.second.first) _ (fresh (by decide)) (by decide)
    have u : Seq (edge K 16 123::Γ) (edge K 16 123) := Seq.top
    have d := ((h.second.spec.spec.weak.mp b.second.first.weak).mp u).mp b.first.weak
    exact eqMove ((k.weak.mp d).mp b.first.weak) u (by decide)
  exact y.intro.intro.proof

private def controls := conj total (conj preservesEmpty preservesMember)
private def meeting : Rule controls (imp bounds (ex 18 (conj (edge K 122 18) (mem 16 18)))) := by
  let Γ := [bounds,controls]
  have h : Seq Γ controls := Seq.top.weak
  have b : Seq Γ bounds := Seq.top
  have a := b.second.second
  have z := ((Seq.mp.liftTree fixed).mp (Seq.pair h.first h.second.first)).mp b
  have m := (h.second.second.spec.spec.spec.mp (Seq.pair b.second.first a.first)).mp z
  have u : Seq Γ (ex 123 (conj (edge K 122 123) (mem 16 123))) := by
    apply Seq.obtainEx (h.first.spec.mp a.first) _ (fresh (by decide)) (by decide)
    have e : Seq (edge K 122 123::Γ) (edge K 122 123) := Seq.top
    exact Seq.witness 123 (Seq.pair e ((m.weak.mp e).mp a.second.second.weak))
  have v : Seq Γ (ex 18 (conj (edge K 122 18) (mem 16 18))) := Alpha.convert u (by decide)
  exact v.intro.intro.proof

private def visible : Rule (conj lifted controls) (imp bounds (edge Height.B 122 16)) := by
  let p := conj lifted controls
  let Γ := [bounds,p]
  have h : Seq Γ p := Seq.top.weak
  have b : Seq Γ bounds := Seq.top
  have e := ((Seq.mp.liftTree meeting).mp h.second).mp b
  have a : Seq Γ (imp (mem 122 D) (mem 122 V)) := h.first.second.first.inst 122 (by decide)
  have c : Seq Γ (imp (mem 16 D) (mem 16 V)) := h.first.second.first.inst 16 (by decide)
  have t : Seq Γ (imp (conj (mem 122 V) (mem 16 V)) (iff (edge Height.B 122 16)
      (ex 18 (conj (edge K 122 18) (mem 16 18))))) :=
    (h.first.second.second.inst 122 (by decide)).spec
  have q := Seq.pair (a.mp b.second.second.first) (c.mp b.second.first)
  exact ((t.mp q).second.mp e).intro.intro.proof

private def descend : Rule (conj (transitive 119) (support Height.B 119))
    (imp bounds (imp (edge Height.B 122 16) (mem 15 119))) := by
  let p := conj (transitive 119) (support Height.B 119)
  let Γ := [edge Height.B 122 16,bounds,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have b : Seq Γ bounds := Seq.top.weak
  have i : Seq Γ (imp (support Height.B 119) (imp (edge Height.B 122 16) (mem 122 119))) :=
    (Seq.mp.liftTree (.generalize 15 firstCoord)).inst 122 (by decide)
  have a : Seq Γ (imp (mem 122 119) (all 2 (imp (mem 2 122) (mem 2 119)))) :=
    h.first.inst 122 (by decide)
  have d : Seq Γ (imp (mem 15 122) (mem 15 119)) :=
    (a.mp ((i.mp h.second).mp Seq.top)).inst 15 (by decide)
  exact (d.mp b.second.second.second.first).intro.intro.intro.proof

private def input := conj layered (conj poolLaw (conj lifted (conj (piece 115 117 118) tests)))

/-- Every element of D belongs to the large image level. A positive
    cell through a set containing the point suffices. No pointwise
    surjectivity of either map is needed. -/
def cover : Rule (conj layered (conj poolLaw (conj lifted (conj (piece 115 117 118) tests))))
    (all 15 (imp (mem 15 D) (mem 15 119))) := by
  have h : Seq [input] input := Seq.top
  have t := h.second.second.second.second
  have s := t.second.first.mp ((Seq.mp.liftTree supportPiece).mp h.second.second.second.first)
  have c := (Seq.mp.liftTree totalK).mp (Seq.pair h.second.first h.second.second.first.first)
  have w := (Seq.mp.liftTree visible).mp
    (Seq.pair h.second.second.first (Seq.pair c t.second.second))
  have j := (Seq.mp.liftTree descend).mp (Seq.pair t.first s)
  have y : Seq [mem 15 D,input] (mem 15 119) := by
    have z := ((Seq.mp.liftTree boxWithEmpty).mp h.first).spec.weak.mp
      (Seq.top (p := mem 15 D))
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.top (p := ex 122 bounds)) _ (fresh (by decide)) (by decide)
    have b : Seq [bounds,ex 122 bounds,mem 15 D,input] bounds := Seq.top
    exact (j.weak.weak.weak.mp b).mp (w.weak.weak.weak.mp b)
  exact (Seq.gen 15 y.intro (fresh (by decide))).intro.proof

end LTF.UG3.Big
