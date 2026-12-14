import LTF.UG1.RelTuple

/-! Set bounds for the Tarski graph. If a and b are arbitrary sets,
two powersets above their union cover every ordered pair. A further
powerset then contains all tuples with these bounds. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth
open Restriction (unordered)

def power (x y : Nat) := all 36 (iff (mem 36 y) (all 37 (imp (mem 37 36) (mem 37 x))))
def pairRule (x y i j k : Nat) := imp (power x y) (imp (mem i x) (imp (mem j x)
  (imp (unordered k i j 19) (mem k y))))

private def unorderedIn : Tree (pairRule 80 81 82 83 84) := by
  let Γ := [mem 37 84,unordered 84 82 83 19,mem 83 80,mem 82 80,power 80 81]
  have u : Seq Γ (unordered 84 82 83 19) := Seq.top.weak
  have i : Seq Γ (mem 82 80) := Seq.top.weak.weak.weak
  have j : Seq Γ (mem 83 80) := Seq.top.weak.weak
  have a : Seq Γ (iff (mem 37 84) (imp (neg (eq 37 82)) (eq 37 83))) :=
    u.inst 37 (by decide +kernel)
  have x : Seq (eq 37 82::Γ) (mem 37 80) := back (i := 37) (j := 82) Seq.top i.weak rfl
  have y : Seq (eq 37 83::Γ) (mem 37 80) := back (i := 37) (j := 83) Seq.top j.weak rfl
  have s := Seq.gen 37 (splitCase (a.first.mp Seq.top) x y).intro (clearSlots (by decide +kernel))
  let Δ := [unordered 84 82 83 19,mem 83 80,mem 82 80,power 80 81]
  have v : Seq Δ (power 80 81) := Seq.top.weak.weak.weak
  have w : Seq Δ (iff (mem 84 81) (all 37 (imp (mem 37 84) (mem 37 80)))) :=
    v.inst 84 (by decide +kernel)
  exact (w.second.mp s).intro.intro.intro.intro.proof

def unorderedAt := Tree.generalize 80 (Tree.generalize 81 (Tree.generalize 82
  (Tree.generalize 83 (Tree.generalize 84 unorderedIn))))

def family (a b y : Nat) := all 36 (all 37 (all 38 (imp
  (conj (mem 37 a) (conj (mem 38 b) (op 36 37 38))) (mem 36 y))))
private def pair := unordered 62 60 61 63
private def data := [power 64 65,power 63 64,Junk.over 62 63,pair]

private def joined : Seq data (conj (mem 60 62) (mem 61 62)) := by
  have h : Seq data pair := Seq.top.weak.weak.weak
  have x : Seq data (iff (mem 60 62) (imp (neg (eq 60 60)) (eq 60 61))) :=
    h.inst 60 (by decide +kernel)
  have y : Seq data (iff (mem 61 62) (imp (neg (eq 61 60)) (eq 61 61))) :=
    h.inst 61 (by decide +kernel)
  exact Seq.pair (x.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 60)) Seq.top)))
    (y.second.mp (Seq.intro (Seq.ax (.refl 61))))

private def bound : Seq data (family 60 61 65) := by
  let p := conj (mem 37 60) (conj (mem 38 61) (op 36 37 38))
  let Γ := p::data
  have h : Seq Γ p := Seq.top
  have a : Seq Γ (power 63 64) := Seq.top.weak.weak
  have b : Seq Γ (power 64 65) := Seq.top.weak
  have u : Seq Γ (Junk.over 62 63) := Seq.top.weak.weak.weak
  have l : Seq Γ (imp (mem 60 62) (imp (mem 37 60) (mem 37 63))) :=
    (u.inst 37 (by decide +kernel)).inst 60 (by decide +kernel)
  have r : Seq Γ (imp (mem 61 62) (imp (mem 38 61) (mem 38 63))) :=
    (u.inst 38 (by decide +kernel)).inst 61 (by decide +kernel)
  have m := (l.mp joined.first.weak).mp h.first
  have n := (r.mp joined.second.weak).mp h.second.first
  have x : Seq Γ (pairRule 63 64 37 37 17) :=
    (((((Seq.mp.liftTree unorderedAt).inst 63 (by decide +kernel)).inst 64 (by decide +kernel)).inst 37
      (by decide +kernel)).inst 37 (by decide +kernel)).inst 17 (by decide +kernel)
  have y : Seq Γ (pairRule 63 64 37 38 18) :=
    (((((Seq.mp.liftTree unorderedAt).inst 63 (by decide +kernel)).inst 64 (by decide +kernel)).inst 37
      (by decide +kernel)).inst 38 (by decide +kernel)).inst 18 (by decide +kernel)
  have z : Seq Γ (pairRule 64 65 17 18 36) :=
    (((((Seq.mp.liftTree unorderedAt).inst 64 (by decide +kernel)).inst 65 (by decide +kernel)).inst 17
      (by decide +kernel)).inst 18 (by decide +kernel)).inst 36 (by decide +kernel)
  have k : Seq Γ (mem 36 65) := by
    apply Seq.obtainEx h.second.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (unordered 17 37 37 19) (conj (unordered 18 37 38 19) (unordered 36 17 18 19))
    have e : Seq (w::ex 18 w::Γ) w := Seq.top
    have f := (((x.mp a).mp m).mp m).weak.weak.mp e.first
    have g := (((y.mp a).mp m).mp n).weak.weak.mp e.second.first
    exact (((z.mp b).weak.weak.mp f).mp g).mp e.second.second
  have d := Seq.gen 38 k.intro (clearSlots (by decide +kernel))
  exact Seq.gen 36 (Seq.gen 37 d (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))

def cover : Tree (all 60 (all 61 (ex 65 (family 60 61 65)))) := by
  have p : Seq [] (ex 62 pair) :=
    fastConvert (((Seq.ax .pair).inst 60 (by decide +kernel)).inst 61 (by decide +kernel)) (by decide +kernel)
  have u : Seq [] (ex 63 (Junk.over 62 63)) :=
    fastConvert ((Seq.mp.liftTree Junk.bound).inst 62 (by decide +kernel)) (by decide +kernel)
  have a : Seq [] (ex 64 (power 63 64)) := fastConvert ((Seq.ax .power).inst 63 (by decide +kernel)) (by decide +kernel)
  have b : Seq [] (ex 65 (power 64 65)) := fastConvert ((Seq.ax .power).inst 64 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (ex 65 (family 60 61 65)) := by
    apply Seq.obtainEx p _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx u.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak.weak.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 65 bound
  exact Tree.generalize 60 (Tree.generalize 61 d.proof)

def assignments (d w : Nat) := all 47 (imp (Tuple.maps 47 100 d) (mem 47 w))

def assign : Rule (family 100 30 65) (imp (power 65 66) (assignments 30 66)) := by
  let Γ := [Tuple.maps 47 100 30,power 65 66,family 100 30 65]
  have t : Seq Γ (Tuple.maps 47 100 30) := Seq.top
  have p : Seq Γ (power 65 66) := Seq.top.weak
  have f : Seq Γ (family 100 30 65) := Seq.top.weak.weak
  have s : Seq Γ (iff (mem 47 66) (all 37 (imp (mem 37 47) (mem 37 65)))) :=
    p.inst 47 (by decide +kernel)
  have r : Seq Γ (all 37 (all 38 (imp (query 47 37 38) (mem 38 30)))) :=
    fastConvert t.second (by decide +kernel)
  have k : Seq (mem 36 47::Γ) (mem 36 65) := by
    apply Seq.obtainEx (t.first.first.spec.weak.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := conj (mem 37 100) (op 36 37 38)
    let Δ := w::ex 38 w::mem 36 47::Γ
    have e : Seq Δ w := Seq.top
    have q : Seq Δ (query 47 37 38) := existsAt 36 (Seq.pair Seq.top.weak.weak e.second) (by decide +kernel)
    have m := r.spec.spec.weak.weak.weak.mp q
    exact f.spec.spec.spec.weak.weak.weak.mp (Seq.pair e.first (Seq.pair m e.second))
  have sub : Seq Γ (all 37 (imp (mem 37 47) (mem 37 65))) :=
    fastConvert (Seq.gen 36 k.intro (clearSlots (by decide +kernel))) (by decide +kernel)
  exact (Seq.gen 47 (s.second.mp sub).intro (clearSlots (by decide +kernel))).intro.intro.proof

def assignmentsExist : Tree (ex 66 (assignments 30 66)) := by
  have a : Seq [] (ex 65 (family 100 30 65)) :=
    ((Seq.mp.liftTree cover).inst 100 (by decide +kernel)).inst 30 (by decide +kernel)
  have p : Seq [] (ex 66 (power 65 66)) := fastConvert ((Seq.ax .power).inst 65 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (ex 66 (assignments 30 66)) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx p.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 66 (((Seq.mp.liftTree assign).mp Seq.top.weak).mp Seq.top)
  exact d.proof

def cell (d w i s : Nat) := conj (mem i 101) (conj (Tuple.maps s 100 d) (op w i s))
def carrier (d w : Nat) := ex 54 (ex 55 (cell d w 54 55))
def bounds (d x : Nat) := all 0 (imp (carrier d 0) (mem 0 x))

def over : Rule (assignments 30 66) (imp (family 101 66 67) (bounds 30 67)) := by
  let Γ := [carrier 30 0,family 101 66 67,assignments 30 66]
  have f : Seq Γ (family 101 66 67) := Seq.top.weak
  have a : Seq Γ (assignments 30 66) := Seq.top.weak.weak
  have t : Seq Γ (imp (Tuple.maps 55 100 30) (mem 55 66)) := a.inst 55 (by decide +kernel)
  have r : Seq Γ (imp (conj (mem 54 101) (conj (mem 55 66) (op 0 54 55))) (mem 0 67)) :=
    ((f.inst 0 (by decide +kernel)).inst 54 (by decide +kernel)).inst 55 (by decide +kernel)
  have k : Seq Γ (mem 0 67) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := cell 30 0 54 55
    have e : Seq (p::ex 55 p::Γ) p := Seq.top
    exact r.weak.weak.mp (Seq.pair e.first (Seq.pair (t.weak.weak.mp e.second.first) e.second.second))
  exact (Seq.gen 0 k.intro (clearSlots (by decide +kernel))).intro.intro.proof

def bounded : Tree (ex 67 (bounds 30 67)) := by
  have a : Seq [] (ex 67 (family 101 66 67)) :=
    fastConvert (((Seq.mp.liftTree cover).inst 101 (by decide +kernel)).inst 66 (by decide +kernel)) (by decide +kernel)
  have d : Seq [] (ex 67 (bounds 30 67)) := by
    apply Seq.obtainEx (Seq.mp.liftTree assignmentsExist) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx a.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 67 (((Seq.mp.liftTree over).mp Seq.top.weak).mp Seq.top)
  exact d.proof

end Truth
end LTF.UG1.Rel
