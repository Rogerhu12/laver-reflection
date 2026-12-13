import LTF.UD1.Injective
import LTF.UD1.Coverage

/-! D01. Pull back multiplication on the orbit. Closure supplies a
representative, injectivity identifies every other proposed index. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Stage (mul elt)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def row (i : Nat) := conj (mem i 70) (represents 120 121 i)
private def existence := all 120 (all 121 (imp rowCol (ex 122 (row 122))))
private def supply := conj listing (conj ranges (conj typedLeft (conj Distribution.inhabited
  (conj OrbitClosure.closed covers))))

private def factors := [left 121 131,left 120 130,rowCol,supply]

private def multiply : Seq factors (ex 122 (row 122)) := by
  have h : Seq factors supply := Seq.top.weak.weak.weak
  have a : Seq factors (left 120 130) := Seq.top.weak
  have b : Seq factors (left 121 131) := Seq.top
  have d := h.second.second.second
  have f : Seq factors (imp (left 121 131) (elt 131)) :=
    (h.second.second.first.inst 121 (by decide)).inst 131 (by decide)
  have g : Seq factors (imp (left 121 131) (onOrbit 131)) :=
    (h.second.first.inst 121 (by decide)).inst 131 (by decide)
  have t : Seq factors (imp (conj (elt 130) (elt 131)) (ex 48 (mul 130 131 48))) :=
    (d.first.inst 130 (by decide)).inst 131 (by decide)
  have p : Seq factors (ex 132 (mul 130 131 132)) :=
    Alpha.convert (t.mp (Seq.pair (h.second.second.first.spec.spec.mp a) (f.mp b))) (by decide)
  have c : Seq factors (imp (onOrbit 130) (imp (onOrbit 131)
      (imp (mul 130 131 132) (onOrbit 132)))) :=
    ((d.second.first.inst 130 (by decide)).inst 131 (by decide)).inst 132 (by decide)
  have z := (c.mp (h.second.first.spec.spec.mp a)).mp (g.mp b)
  have v : Seq factors (imp (onOrbit 132) (representable 132)) :=
    d.second.second.inst 132 (by decide)
  apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx (v.weak.mp (z.weak.mp Seq.top)) _ (fresh (by decide)) (by decide)
  let Γ := conj (mem 122 70) (left 122 132)::mul 130 131 132::factors
  have w : Seq Γ (conj (mem 122 70) (left 122 132)) := Seq.top
  have m : Seq Γ (mul 130 131 132) := Seq.top.weak
  have r := Seq.pair a.weak.weak (Seq.pair b.weak.weak (Seq.pair w.second m))
  exact Seq.witness 122 (Seq.pair w.first (Seq.witness 130 (Seq.witness 131 (Seq.witness 132 r))))

private def productExists : Rule supply existence := by
  let Γ := [rowCol,supply]
  have h : Seq Γ supply := Seq.top.weak
  have a : Seq Γ rowCol := Seq.top
  have y : Seq Γ (imp (mem 121 70) (enumerated 121)) := h.first.inst 121 (by decide)
  have v : Seq Γ (ex 131 (left 121 131)) := Alpha.convert (y.mp a.second) (by decide)
  have r : Seq Γ (ex 122 (row 122)) := by
    apply Seq.obtainEx (h.first.spec.mp a.first) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx v.weak multiply (fresh (by decide)) (by decide)
  exact (Seq.gen 120 (Seq.gen 121 r.intro (fresh (by decide))) (fresh (by decide))).intro.proof

private def unique := all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq 122 123)))
private def cellLaws := conj typedLeft (conj singleLeft (conj Kernel.det (injective 70)))
private def lhs := conj (left 120 130) (conj (left 121 131)
  (conj (left 122 132) (mul 130 131 132)))
private def rhs := conj (left 120 80) (conj (left 121 81)
  (conj (left 123 82) (mul 80 81 82)))
private def ctx := [rhs,lhs,mem 123 70,mem 122 70,cellLaws]

private def compareCells : Seq ctx (eq 122 123) := by
  have h : Seq ctx cellLaws := Seq.top.weak.weak.weak.weak
  have a : Seq ctx lhs := Seq.top.weak
  have b : Seq ctx rhs := Seq.top
  have x : Seq ctx (imp (left 120 80) (imp (left 120 130) (eq 80 130))) :=
    (h.second.first.spec.inst 80 (by decide)).inst 130 (by decide)
  have y : Seq ctx (imp (left 121 81) (imp (left 121 131) (eq 81 131))) :=
    ((h.second.first.inst 121 (by decide)).inst 81 (by decide)).spec
  have m : Seq ctx (mul 130 81 82) :=
    eqMove ((x.mp b.first).mp a.first) b.second.second.second (by decide)
  have n : Seq ctx (mul 130 131 82) :=
    eqMove ((y.mp b.second.first).mp a.second.first) m (by decide)
  have t : Seq ctx (imp (left 121 131) (elt 131)) :=
    (h.first.inst 121 (by decide)).inst 131 (by decide)
  have u := Seq.pair (h.first.spec.spec.mp a.first) (t.mp a.second.first)
  have d : Seq ctx (imp (conj (elt 130) (elt 131)) (all 45 (all 46
      (imp (mul 130 131 45) (imp (mul 130 131 46) (eq 45 46)))))) :=
    (h.second.second.first.inst 130 (by decide)).inst 131 (by decide)
  have f : Seq ctx (imp (mul 130 131 82) (imp (mul 130 131 132) (eq 82 132))) :=
    ((d.mp u).inst 82 (by decide)).inst 132 (by decide)
  have r : Seq ctx (left 123 132) := eqMove ((f.mp n).mp a.second.second.second)
    b.second.second.first (by decide)
  have k : Seq ctx (imp (mem 122 70) (imp (mem 123 70)
      (imp (meet 122 123 132) (eq 122 123)))) :=
    ((h.second.second.second.inst 122 (by decide)).inst 123 (by decide)).inst 132 (by decide)
  exact ((k.mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak).mp (Seq.pair a.second.second.first r)

private def identify : Rule cellLaws (imp (mem 122 70) (imp (mem 123 70)
    (imp (represents 120 121 122) (imp (represents 120 121 123) (eq 122 123))))) := by
  have a := OpenB.hide 82 compareCells (fresh (by decide)) (by decide)
  have b := OpenB.hide 81 a (fresh (by decide)) (by decide)
  have c := OpenB.hide 80 b (fresh (by decide)) (by decide)
  have t := Alpha.sound 15 (represents 120 121 123) (ex 80 (ex 81 (ex 82 rhs))) (by decide)
  have u : Seq [represents 120 121 123,lhs,mem 123 70,mem 122 70,cellLaws] (eq 122 123) :=
    c.intro.weak.mp ((Seq.mp.liftTree t).mp Seq.top)
  have r := OpenB.hide 132 u.intro (fresh (by decide)) (by decide)
  have s := OpenB.hide 131 r (fresh (by decide)) (by decide)
  have v := OpenB.hide 130 s (fresh (by decide)) (by decide)
  exact v.intro.intro.intro.intro.proof

private def assemble : Rule (conj existence cellLaws) total := by
  let Γ := [row 122,rowCol,conj existence cellLaws]
  have h : Seq Γ (conj existence cellLaws) := Seq.top.weak.weak
  have a : Seq Γ (row 122) := Seq.top
  have d := ((Seq.mp.liftTree identify).mp h.second).mp a.first
  have u : Seq Γ unique := by
    apply Seq.gen 123 _ (fresh (by decide))
    apply Seq.intro
    exact (d.weak.mp Seq.top).mp a.second.weak
  have p : Seq [conj existence cellLaws] total := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.gen 121 _ (fresh (by decide))
    apply Seq.intro
    have v : Seq [rowCol,conj existence cellLaws] (conj existence cellLaws) := Seq.top.weak
    apply Seq.obtainEx (v.first.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 122 (Seq.pair a.first (Seq.pair a.second u))
  exact p.intro.proof

def totality : Rule sized total := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have b := c.first.first
  have i := b.first.second.second.second.first.second.first
  have l := b.second.first.first.second
  have a := b.first.second.first
  have t := (Seq.mp.liftTree leftTyped).mp (Seq.pair a.first.first l.first)
  have p := (Seq.mp.liftTree listRows).mp (Seq.pair i c.second.first.first)
  have e := (Seq.mp.liftTree rangeOnOrbit).mp c.second.first
  have m := ((Seq.mp.liftTree Distribution.outputs).mp a.second.first).first
  have k := (Seq.mp.liftTree coverage).mp h
  have v := Seq.pair p (Seq.pair e (Seq.pair t
    (Seq.pair m (Seq.pair b.second.first.second.first k))))
  have s := (Seq.mp.liftTree leftSingle).mp h
  have f := (Seq.mp.liftTree Kernel.functional).mp a.second.first
  have n := (Seq.mp.liftTree distinctRows).mp h
  have z := Seq.pair t (Seq.pair s (Seq.pair f n))
  exact ((Seq.mp.liftTree assemble).mp
    (Seq.pair ((Seq.mp.liftTree productExists).mp v) z)).intro.proof

#print axioms totality
end LTF.UD1
