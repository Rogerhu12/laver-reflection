/- Adapted for the G14 column construction from LTF/UG3/Pool.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Square

namespace LTF.UG2.Column.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D F pool)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def resident := conj (valid 108 106) (conj (agrees F 108)
  (conj (edge F 27 106) (all 109 (imp (edge F 27 109) (eq 109 106)))))

def onDomain := all 122 (imp (mem 122 D) (ex 123 (edge F 122 123)))

private def mapTotal : Rule (conj (Coordinate.total 108 D) (agrees F 108)) onDomain := by
  let p := conj (Coordinate.total 108 D) (agrees F 108)
  let Γ := [mem 122 D,p]
  have h : Seq Γ p := Seq.top.weak
  have u : Seq Γ (imp (mem 122 D) (ex 37 ((LevelQuery.unique 108).change 36 122))) :=
    h.first.inst 122 (by decide)
  have e : Seq Γ (iff (EntryCanon.query 108 122 37) (edge 108 122 37)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 122 (by decide)).inst 37 (by decide)
  have b : Seq Γ (imp (mem 122 D) (all 105 (iff (edge F 122 105) (edge 108 122 105)))) :=
    h.second.inst 122 (by decide)
  have d : Seq Γ (iff (edge F 122 37) (edge 108 122 37)) :=
    (b.mp Seq.top).inst 37 (by decide)
  have t : Seq Γ (ex 37 (edge F 122 37)) := by
    apply Seq.obtainEx (u.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (d.second.weak.mp (e.first.weak.mp Seq.top.first))
  have a : Seq Γ (ex 123 (edge F 122 123)) := Alpha.convert t (by decide)
  exact (Seq.gen 122 a.intro (fresh (by decide))).intro.proof

private def fromResident : Rule (eligible F) onDomain := by
  have h : Seq [resident] resident := Seq.top
  have t : Seq [resident] (Coordinate.total 108 D) :=
    Alpha.convert h.first.second.second.second.first.first.first.second (by decide)
  have a := (Seq.mp.liftTree mapTotal).mp (Seq.pair t h.second.first)
  exact (Height.unpack [106,107,108] a (by decide)).intro.proof

/-- A representative can extend the elementary graph outside D. Every
member of D still has an image in that very representative. -/
def totalF : Rule (conj poolLaw (mem F pool)) onDomain := by
  let p := conj poolLaw (mem F pool)
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    h.first.inst F (by decide)
  exact ((Seq.mp.liftTree fromResident).mp (t.first.mp h.second).second).intro.proof

end LTF.UG2.Column.Square
