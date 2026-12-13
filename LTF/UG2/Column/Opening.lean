/- Adapted for the G14 column construction from LTF/UG3/Opening.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Basic
import LTF.UG2.Column.Pool

/-! Source of a nonidentity product. Fix the actual codomain height, both maps of
    the pool entry, and the column before opening a smaller rank. -/
namespace LTF.UG2.Column.Interpolation
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (F D gamma pool clean)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def targetTrans := all Height.j (imp (mem Height.j 1) (all 2 (imp (mem 2 Height.j) (mem 2 1))))
def actual := conj (valid 108 1) (agrees F 108)
def belongs := conj representative (edge F gamma 1)
def presented := conj (clean 3) (conj belongs (conj (mem F 84)
  (conj actual (conj targetTrans Square.onDomain))))
def column := conj (Stage.elt 41) (coords 41)
def opened := conj basis (conj Height.source (conj presented column))
def openingNames := [F,107,108]
def opening := all 1 (all 3 (imp Height.source (Height.block openingNames opened)))

private def entry := conj (valid 108 106) (conj (agrees F 108)
  (conj (edge F gamma 106) (all 109 (imp (edge F gamma 109) (eq 109 106)))))

/-- The height in H is not an upper bound on a separately chosen
    elementary map. Its slot is equal to the height in the pool test. -/
private def fixTarget : Rule (edge F gamma 1)
    (imp (eligible F) (ex 107 (ex 108 (conj actual targetTrans)))) := by
  let Γ := [entry,edge F gamma 1]
  have e : Seq Γ entry := Seq.top
  have u : Seq Γ (imp (edge F gamma 1) (eq 1 106)) :=
    e.second.second.second.inst 1 (by decide)
  have j : Seq Γ (eq 106 1) := by
    apply Seq.raa (Seq.ax (.refl 106))
    exact eqMove (u.mp Seq.top.weak).weak (Seq.top (p := neg (eq 106 1))) rfl
  have t : Seq Γ targetTrans := by
    have a : Seq Γ (all Height.j (imp (mem Height.j 106)
        (all 2 (imp (mem 2 Height.j) (mem 2 106))))) :=
      Alpha.convert e.first.second.first.first.first (by decide)
    exact eqMove j a (by decide)
  have r : Seq Γ (valid 108 1) := eqMove j e.first (by decide +kernel)
  have k := Seq.witness 107 (Seq.witness 108 (Seq.pair (Seq.pair r e.second.first) t))
  exact (Height.unpack [106,107,108] k (by decide +kernel)).intro.intro.proof

private def resident : Rule poolLaw (imp belongs (ex 107 (ex 108
    (conj (mem F 84) (conj actual (conj targetTrans Square.onDomain)))))) := by
  let Γ := [belongs,poolLaw]
  have a : Seq Γ poolLaw := Seq.top.weak
  have b : Seq Γ belongs := Seq.top
  have s : Seq Γ (iff (mem F pool) (conj (mem F 84) (eligible F))) :=
    a.inst F (by decide +kernel)
  have k := s.first.mp b.first.first
  have z := ((Seq.mp.liftTree fixTarget).mp b.second).mp k.second
  have d := (Seq.mp.liftTree Square.totalF).mp (Seq.pair a b.first.first)
  let c := conj actual targetTrans
  have w : Seq [c,ex 108 c,belongs,poolLaw] c := Seq.top
  have r : Seq Γ (ex 107 (ex 108 (conj (mem F 84)
      (conj actual (conj targetTrans Square.onDomain))))) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 107 (Seq.witness 108 (Seq.pair k.first.weak.weak
      (Seq.pair w.first (Seq.pair w.second d.weak.weak))))
  exact r.intro.intro.proof

private def headData := conj (mem F 84) (conj actual (conj targetTrans Square.onDomain))
private def pack : Rule basis (imp Height.source (imp (clean 3)
    (imp belongs (imp headData (imp column (Height.block openingNames opened)))))) := by
  let Γ := [column,headData,belongs,clean 3,Height.source,basis]
  have a : Seq Γ basis := Seq.top.weak.weak.weak.weak.weak
  have b : Seq Γ Height.source := Seq.top.weak.weak.weak.weak
  have c : Seq Γ (clean 3) := Seq.top.weak.weak.weak
  have d : Seq Γ belongs := Seq.top.weak.weak
  have h : Seq Γ headData := Seq.top.weak
  have z : Seq Γ opened := Seq.pair a (Seq.pair b (Seq.pair (Seq.pair c (Seq.pair d h)) Seq.top))
  have k := Seq.witness F (Seq.witness 107 (Seq.witness 108 z))
  exact k.intro.intro.intro.intro.intro.intro.proof

/-- The old trace, the pool representative and its elementary comparison
    map stay in scope together. In particular the column is fixed before
    comparing different visible queries. -/
def openSource : Rule basis opening := by
  let Γ := [Height.source,basis]
  have h : Seq Γ basis := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top
  have c := (Seq.mp.liftTree getCarrier).mp h
  have a := ((Seq.mp.liftTree sourceGuard).mp h).spec.spec.mp s
  have r := (((Seq.mp.liftTree pack).mp h).mp s).mp a.first
  have u : Seq Γ (Height.block openingNames opened) := by
    apply Seq.obtainEx a.second _ (fresh (by decide +kernel)) (by decide +kernel)
    have b : Seq (belongs::Γ) belongs := Seq.top
    have w := ((Seq.mp.liftTree resident).mp c.first.second.weak).mp b
    apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact ((r.weak.mp b).weak.weak.mp Seq.top).mp h.second.weak.weak.weak
  have v := Seq.gen 3 u.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 v (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Column.Interpolation
