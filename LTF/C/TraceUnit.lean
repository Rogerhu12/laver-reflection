import LTF.C.TraceNonunit

/-!
# The unit input and totality of one column

The identity trace tests reverse membership. The image of a common
segment by the identity therefore has the same cells as the segment.
Combining its agreement with the right trace and existence of a common
segment gives the left unit law. Totality and uniqueness include
outputs outside the carrier in the uniqueness test.
-/
namespace LTF.C.Hilbert.TraceUnit
open Formula
open Descent (I R edge)
open Height (D T tests inSquare cell pairAt)
open Stage (elt covered)
open TraceProduct (both hitAt actAt product domainFacts)
open TraceNonunit (fields answer nonunit)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def Y := 49
def identity := tests D (iff (cell I) (mem 16 15))
def filled := tests D (ex 17 both)
def coherent := tests D (all 17 (imp both (iff (cell 17) (cell Y))))
def unitInput := conj (conj (elt I) (elt Y)) (conj identity (conj filled coherent))
def firstRow := conj (edge R I Y) (all 48 (imp (edge R I 48) (eq Y 48)))
def total := all 3 (imp (elt 3) answer)

private def rule := all 13 (imp (pairAt 13) (iff (edge I 17 13) (mem 13 17)))

private def access : Tree (imp domainFacts (imp identity
    (tests D (all 17 (imp both rule))))) := by
  have v : Seq [identity,domainFacts] (tests D (all 17 (imp both rule))) := by
    apply Seq.gen 15 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 17 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 13 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [pairAt 13,both,inSquare D,identity,domainFacts]
    have l : Seq Γ identity := Seq.top.weak.weak.weak
    have d : Seq Γ domainFacts := Seq.top.weak.weak.weak.weak
    have s := ((Seq.mp.liftTree TraceProduct.supports).mp d).spec.spec.mp Seq.top.weak.weak
    have a : Seq Γ (imp (conj (mem 17 D) (mem 13 D))
        (iff (edge I 17 13) (mem 13 17))) :=
      (l.inst 17 (by decide)).inst 13 (by decide)
    exact a.mp (Seq.pair (s.first.spec.mp Seq.top.weak) (s.second.spec.mp Seq.top))
  exact v.intro.intro.proof

private def seen := conj (mem 13 17) (pairAt 13)

private def atSegment : Tree (imp rule (iff (cell 17) (ex 13 (hitAt I)))) := by
  have f : Seq [cell 17,rule] (ex 13 (hitAt I)) := by
    have h : Seq [cell 17,rule] rule := Seq.top.weak
    have w : Seq [cell 17,rule] (ex 13 seen) :=
      (Seq.mp.liftTree (Alpha.sound 2 (cell 17) (ex 13 seen) (by decide))).mp Seq.top
    apply Seq.obtainEx w _ (fresh (by decide)) (by decide)
    have z : Seq [seen,cell 17,rule] seen := Seq.top
    exact Seq.witness 13 (Seq.pair z.second ((h.spec.weak.mp z.second).second.mp z.first))
  have g : Seq [ex 13 (hitAt I),rule] (cell 17) := by
    have h : Seq [ex 13 (hitAt I),rule] rule := Seq.top.weak
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have z : Seq [hitAt I,ex 13 (hitAt I),rule] (hitAt I) := Seq.top
    have w := Seq.witness 13 (Seq.pair ((h.spec.weak.mp z.first).first.mp z.second) z.first)
    exact (Seq.mp.liftTree (Alpha.sound 2 (ex 13 seen) (cell 17) (by decide))).mp w
  exact (Seq.pair f.intro g.intro).intro.proof

def action : Tree (imp domainFacts (imp identity (imp filled (imp coherent
    (tests D (iff (cell Y) (actAt I))))))) := by
  let Γ := [inSquare D,coherent,filled,identity,domainFacts]
  have c : Seq Γ coherent := Seq.top.weak
  have s : Seq Γ filled := Seq.top.weak.weak
  have u : Seq Γ identity := Seq.top.weak.weak.weak
  have d : Seq Γ domainFacts := Seq.top.weak.weak.weak.weak
  have l := (((Seq.mp.liftTree access).mp d).mp u).spec.spec.mp Seq.top
  have r := c.spec.spec.mp Seq.top
  have f : Seq (cell Y::Γ) (actAt I) := by
    apply Seq.obtainEx (s.spec.spec.mp Seq.top).weak _ (fresh (by decide)) (by decide)
    have p : Seq (both::cell Y::Γ) both := Seq.top
    have t := (Seq.mp.liftTree atSegment).mp (l.spec.weak.weak.mp p)
    have z := (r.spec.weak.weak.mp p).second.mp Seq.top.weak
    exact Seq.witness 17 (Seq.pair p (t.first.mp z))
  have g : Seq (actAt I::Γ) (cell Y) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := conj both (ex 13 (hitAt I))
    have p : Seq (q::actAt I::Γ) q := Seq.top
    have t := (Seq.mp.liftTree atSegment).mp (l.spec.weak.weak.mp p.first)
    exact (r.spec.weak.weak.mp p.first).first.mp (t.second.mp p.second)
  have t := Seq.gen 16 (Seq.pair f.intro g.intro).intro (fresh (by decide))
  exact (Seq.gen 15 t (fresh (by decide))).intro.intro.intro.intro.proof

def unit : Tree (imp fields (imp unitInput firstRow)) := by
  let Γ := [unitInput,fields]
  have u : Seq Γ unitInput := Seq.top
  have f : Seq Γ fields := Seq.top.weak
  have l := f.second.first
  have i : Seq Γ (Height.clean I) :=
    ((l.inst I (by decide +kernel)).first.mp u.first.first).first
  have y : Seq Γ (Height.clean Y) :=
    ((l.inst Y (by decide +kernel)).first.mp u.first.second).first
  have b := ((((Seq.mp.liftTree action).mp f.first).mp u.second.first).mp
    u.second.second.first).mp u.second.second.second
  have p : Seq Γ (product I Y) := Seq.pair y b
  have c := f.second.second.inst I (by decide +kernel)
  have e : Seq Γ (edge R I Y) :=
    (c.inst Y (by decide +kernel)).second.mp (Seq.pair i p)
  have r : Seq Γ (iff (edge R I 48) (TraceProduct.criterion I 48)) :=
    c.inst 48 (by decide +kernel)
  let z := Tree.generalize 3 (Tree.generalize 47 TraceProduct.unique)
  have a : Seq Γ (imp (product I Y) (imp (product I 48) (eq Y 48))) :=
    ((Seq.mp.liftTree z).inst I (by decide +kernel)).inst Y (by decide +kernel)
  have m : Seq Γ (all 48 (imp (edge R I 48) (eq Y 48))) := by
    apply Seq.gen 48 _ (fresh (by decide +kernel))
    apply Seq.intro
    exact (a.mp p).weak.mp (r.first.weak.mp Seq.top).second
  exact (Seq.pair e m).intro.intro.proof

private def atUnit : Tree (imp firstRow (imp (elt Y) (answer.change 3 I))) := by
  let Γ := [elt Y,firstRow]
  have a : Seq Γ (conj (elt Y) firstRow) := Seq.pair Seq.top Seq.top.weak
  let n := all T (neg (conj (elt T) (conj (edge R I T)
    (all 48 (imp (edge R I 48) (eq T 48))))))
  have h : Seq (n::Γ) n := Seq.top
  exact (Seq.deny a.weak (h.inst Y (by decide))).intro.intro.proof

private def combine : Tree (imp (answer.change 3 I) (imp nonunit total)) := by
  have z : Seq [nonunit,answer.change 3 I] total := by
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [neg answer,elt 3,nonunit,answer.change 3 I]
    have a : Seq Γ nonunit := Seq.top.weak.weak
    have b : Seq Γ (answer.change 3 I) := Seq.top.weak.weak.weak
    have n : Seq Γ (neg (eq 3 I)) :=
      Seq.deny b.weak (((Seq.ax (.eqChange 3 I (neg answer) (by decide))).mp
        Seq.top).mp Seq.top.weak)
    exact Seq.raa ((a.spec.mp Seq.top.weak).mp n) Seq.top
  exact z.intro.intro.proof

def derive : Tree (imp fields (imp unitInput
    (imp Height.interpolation (imp covered total)))) := by
  let Γ := [covered,Height.interpolation,unitInput,fields]
  have u : Seq Γ unitInput := Seq.top.weak.weak
  have f : Seq Γ fields := Seq.top.weak.weak.weak
  have r := ((Seq.mp.liftTree unit).mp f).mp u
  have a := ((Seq.mp.liftTree atUnit).mp r).mp u.first.second
  have b := (((Seq.mp.liftTree TraceNonunit.pointwise).mp f).mp Seq.top.weak).mp Seq.top
  exact (((Seq.mp.liftTree combine).mp a).mp b).intro.intro.intro.intro.proof

def tape : Checked (imp fields (imp unitInput
    (imp Height.interpolation (imp covered total)))) := compile derive

#check tape
#print axioms tape
end LTF.C.Hilbert.TraceUnit
