import LTF.C.GeometryOrbit

/-! A one-point right-closed set contains the unit by height descent.
Thus there is only one idempotent. No finiteness or choice assumption
on the carrier is used. -/
namespace LTF.C.Hilbert.C2.Geometry.Idempotent
open Formula
open Descent (edge I A H X R)
open Stage (elt mul)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def point := all 3 (iff (mem 3 X) (eq 3 41))
private def pair := Restriction.unordered X 41 41 3
private def make : Tree (ex X point) := by
  have p : Seq [] (ex X pair) :=
    Alpha.convert (((Seq.ax .pair).inst 41 (by decide)).inst 41 (by decide)) (by decide)
  have a : Seq [pair] pair := Seq.top
  have b := a.spec.first.weak.mp (Seq.top : Seq [mem 3 X,pair] (mem 3 X))
  have u : Seq [mem 3 X,pair] (eq 3 41) := Seq.raa (b.weak.mp Seq.top) Seq.top
  have e : Seq [eq 3 41,pair] (eq 3 41) := Seq.top
  have r := a.spec.second.weak.mp (Seq.intro e.weak)
  have q := Seq.gen 3 (Seq.pair u.intro r.intro) (fresh (by decide))
  exact Tree.mp (Stage.liftEx X q.intro.proof) p.proof

private def occupied : Rule point Descent.nonempty := by
  have h : Seq [point] point := Seq.top
  have t : Seq [point] (mem 41 X) := (h.inst 41 (by decide)).second.mp (Seq.ax (.refl 41))
  exact (Alpha.convert (Seq.witness 41 t) (q:=Descent.nonempty) (by decide)).intro.proof

private def covered : Rule Stage.covered (imp (elt 41) (imp point Descent.cover)) := by
  let Γ := [mem 3 X,point,elt 41,Stage.covered]
  have h : Seq Γ point := Seq.top.weak
  have t : Seq Γ Stage.covered := Seq.top.weak.weak.weak
  have e := h.spec.first.mp Seq.top
  have a : Seq Γ (elt 3) := ((Seq.ax (.classic (elt 41) (elt 3))).mp
    ((Seq.ax (.eqChange 3 41 (neg (elt 3)) (by decide))).mp e)).mp Seq.top.weak.weak
  have b := (t.inst 3 (by decide)).mp a
  exact (Seq.gen 3 b.intro (fresh (by decide))).intro.intro.intro.proof

private def idem := conj (elt 41) (mul 41 41 41)
private def selfOnly := all 4 (imp (mul 41 41 4) (eq 4 41))
private def unique : Rule Stage.total (imp idem selfOnly) := by
  let Γ := [mul 41 41 4,idem,Stage.total]
  have h : Seq Γ Stage.total := Seq.top.weak.weak
  have i : Seq Γ idem := Seq.top.weak
  have v := (h.spec.inst 41 (by decide)).mp (Seq.pair i.first i.first)
  have d : Seq Γ (eq 4 41) := by
    apply Seq.obtainEx v _ (fresh (by decide)) (by decide)
    let p := conj (elt 43) (conj (mul 41 41 43) (all 44 (imp (mul 41 41 44) (eq 43 44))))
    have a : Seq (p::Γ) p := Seq.top
    have e := (a.second.second.inst 4 (by decide)).mp Seq.top.weak
    exact eqMove e ((a.second.second.inst 41 (by decide)).mp i.second.weak) (by decide)
  exact (Seq.gen 4 d.intro (fresh (by decide))).intro.intro.proof

private def rightClosed : Rule (Stage.column 41) (imp (elt 41) (imp selfOnly
    (imp point Descent.rightClosed))) := by
  let row := conj (mem 3 X) (edge R 3 4)
  let Γ := [row,point,selfOnly,elt 41,Stage.column 41]
  have a : Seq Γ row := Seq.top
  have p : Seq Γ point := Seq.top.weak
  have s : Seq Γ selfOnly := Seq.top.weak.weak
  have c : Seq Γ (Stage.column 41) := Seq.top.weak.weak.weak.weak
  have e := p.spec.first.mp a.first
  have t : Seq Γ (edge R 41 4) := eqMove e a.second (by decide)
  have u : Seq Γ (iff (edge R 41 4) (mul 41 41 4)) :=
    ((c.inst 41 (by decide)).mp Seq.top.weak.weak.weak).inst 4 (by decide)
  have v := (p.inst 4 (by decide)).second.mp (s.spec.mp (u.first.mp t))
  have m := Seq.gen 4 v.intro (fresh (by decide))
  exact (Seq.gen 3 m (fresh (by decide))).intro.intro.intro.intro.proof

def hypotheses := conj (transitive A) (conj Stage.covered (conj Stage.total
  (Stage.allColumns Stage.localData)))
private def localColumn := conj (Stage.column 41) Stage.localData
private def uniqueUnit : Rule hypotheses (imp idem (imp localColumn (eq 41 I))) := by
  let Γ := [point,localColumn,idem,hypotheses]
  have p : Seq Γ point := Seq.top
  have l : Seq Γ localColumn := Seq.top.weak
  have i : Seq Γ idem := Seq.top.weak.weak
  have h : Seq Γ hypotheses := Seq.top.weak.weak.weak
  have a := (Seq.mp.liftTree occupied).mp p
  have b := (((Seq.mp.liftTree covered).mp h.second.first).mp i.first).mp p
  have f := ((Seq.mp.liftTree unique).mp h.second.second.first).mp i
  have c := ((((Seq.mp.liftTree rightClosed).mp l.first).mp i.first).mp f).mp p
  let u := imp Height.presentations (imp Height.interpolation
    (imp (transitive A) (imp Descent.nonempty (imp Descent.cover
      (imp Descent.rightClosed Descent.found)))))
  have t : Seq Γ u := Seq.mp.liftTree (Tree.omitBind u u.bound Height.unitFromInterpolation)
  have d := (((((t.mp l.second.first).mp l.second.second).mp h.first).mp a).mp b).mp c
  have e : Seq Γ (eq 41 I) := by
    apply Seq.obtainEx d _ (fresh (by decide +kernel)) (by decide)
    have m : Seq (conj (mem 3 X) (eq 3 I)::Γ) (conj (mem 3 X) (eq 3 I)) := Seq.top
    exact eqMove (p.spec.first.weak.mp m.first) m.second (by decide)
  have v : Seq [localColumn,idem,hypotheses] (eq 41 I) :=
    Seq.obtainEx (Seq.mp.liftTree make) e (fresh (by decide +kernel)) (by decide)
  exact v.intro.intro.intro.proof

def only := all 41 (imp (elt 41) (imp (mul 41 41 41) (eq 41 I)))
def derive : Rule hypotheses only := by
  let Γ := [mul 41 41 41,elt 41,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak
  have e : Seq Γ (elt 41) := Seq.top.weak
  have a := h.second.second.second.spec.mp e
  have k := ((Seq.mp.liftTree uniqueUnit).mp h).mp (Seq.pair e Seq.top)
  have w : Seq (localColumn::Γ) (eq 41 I) := k.weak.mp Seq.top
  have d := (Height.unpack [R,Height.segments] w (by decide +kernel)).intro.mp a
  exact (Seq.gen 41 d.intro.intro (fresh (by decide +kernel))).intro.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.C2.Geometry.Idempotent
