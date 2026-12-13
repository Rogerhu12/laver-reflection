import LTF.C.Readout.Injective

/-!
# Table coordinates on the orbit

The interval from zero to the return index r labels exactly the orbit.
The unit has label zero, and the j-th entry of Q for j < r has label
j+1. Every assertion below belongs to the pure ZF proof language.
-/
namespace LTF.C.Hilbert.Readout.Coordinates
open Formula
open Descent (edge I)
open Orbit (Q)
open OrbitClosure (hit)
open OrbitCover (le interval)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def entry (j i x : Nat) := conj (mem j 1) (conj (succAt j i) (edge Q j x))
def positive (i x : Nat) := ex 16 (entry 16 i x)
def atZero (i x : Nat) := conj (vacuous i) (eq x I)
def label (i x : Nat) := imp (neg (atZero i x)) (positive i x)
def total := all 63 (imp (le 63 1) (ex 60 (label 63 60)))
def onto := all 60 (imp (hit 60) (ex 63 (conj (le 63 1) (label 63 60))))
def single := all 63 (all 60 (all 61 (imp (label 63 60)
  (imp (label 63 61) (eq 60 61)))))
def unique := all 60 (all 63 (all 64 (imp (label 63 60)
  (imp (label 64 60) (eq 63 64)))))
def laws := conj total (conj onto (conj single unique))

private def nat (i : Nat) := inductiveAtZero.change 0 i
private def prev (j i n : Nat) := conj (mem j n) (conj (nat j) (succAt j i))
private def predAt (n : Nat) := all 63 (imp (le 63 n)
  (imp (neg (vacuous 63)) (ex 16 (prev 16 63 n))))

private def zero : Tree (Induction.base (predAt 0)) := by
  let Γ := [neg (vacuous 63),le 63 4,vacuous 4]
  have z : Seq Γ (vacuous 4) := Seq.top.weak.weak
  have h : Seq Γ (le 63 4) := Seq.top.weak
  have u : Seq Γ (neg (mem 63 4)) := z.inst 63 (by decide)
  have t : Seq Γ (neg (vacuous 4)) :=
    eqMove (h.mp u) (Seq.top : Seq Γ (neg (vacuous 63))) (by decide)
  have v : Seq Γ (ex 16 (prev 16 63 4)) := Seq.boom z t
  exact Tree.generalize 4 (Seq.gen 63 v.intro.intro (fresh (by decide))).intro.proof

private def ctx := [neg (vacuous 63),le 63 5,succAt 4 5,predAt 4,nat 4]

private def carry : Seq (mem 63 5::ctx) (ex 16 (prev 16 63 5)) := by
  let Γ := mem 63 5::ctx
  have w : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have t : Seq Γ (predAt 4) := Seq.top.weak.weak.weak.weak
  have h : Seq Γ (iff (mem 63 5) (le 63 4)) := w.inst 63 (by decide)
  have s : Seq Γ (iff (mem 16 5) (le 16 4)) := w.inst 16 (by decide)
  apply Seq.obtainEx ((t.spec.mp (h.first.mp Seq.top)).mp Seq.top.weak)
    _ (fresh (by decide)) (by decide)
  have p : Seq (prev 16 63 4::Γ) (prev 16 63 4) := Seq.top
  have m := s.second.weak.mp (Seq.intro (Seq.boom p.first.weak Seq.top))
  exact Seq.witness 16 (Seq.pair m p.second)

private def latest : Seq (neg (mem 63 5)::ctx) (ex 16 (prev 16 63 5)) := by
  let Γ := neg (mem 63 5)::ctx
  have w : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have t : Seq Γ (le 63 5) := Seq.top.weak.weak
  have u : Seq Γ (nat 4) := Seq.top.weak.weak.weak.weak.weak
  have s : Seq Γ (iff (mem 4 5) (le 4 4)) := w.inst 4 (by decide)
  have a := s.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have r : Seq Γ (succAt 4 63) := by
    have z : Seq (neg (succAt 4 63)::Γ) (neg (succAt 4 5)) :=
      eqMove (t.weak.mp Seq.top.weak) (Seq.top : Seq (neg (succAt 4 63)::Γ) (neg (succAt 4 63)))
        (by decide)
    exact Seq.raa w.weak z
  have v : Seq Γ (prev 4 63 5) := Seq.pair a (Seq.pair u r)
  apply Seq.deny v.weak
  let p := all 16 (neg (prev 16 63 5))
  exact (Seq.top : Seq (p::Γ) p).inst 4 (by decide)

private def advance : Tree (Induction.onNaturals (predAt 0)) := by
  have d : Seq ctx (ex 16 (prev 16 63 5)) := by
    have a : Seq (neg (ex 16 (prev 16 63 5))::ctx) (neg (mem 63 5)) :=
      Seq.deny (carry.intro.weak.weak.mp Seq.top) Seq.top.weak
    exact Seq.raa (latest.intro.weak.mp a) Seq.top
  have w := Seq.gen 63 d.intro.intro (fresh (by decide))
  have k := Seq.gen 5 w.intro (fresh (by decide))
  exact Tree.generalize 4 k.intro.intro.proof

def predecessors : Tree (Induction.result (predAt 0)) :=
  Tree.mp (Tree.mp (Induction.guardedProof (predAt 0)
    ⟨by decide,by decide,by decide,by decide⟩) zero) advance

private def input := conj Orbit.indices (conj Reduction.positive OrbitCover.cover)
private def allCtx := [neg (ex 60 (label 63 60)),le 63 1,input]

private def notZero : Seq allCtx (neg (vacuous 63)) := by
  have b : Seq (vacuous 63::allCtx) (label 63 I) := by
    have z : Seq (vacuous 63::allCtx) (atZero 63 I) := Seq.pair Seq.top (Seq.ax (.refl I))
    exact Seq.intro (Seq.boom z.weak Seq.top)
  apply Seq.deny _ (Seq.top.weak : Seq (vacuous 63::allCtx) (neg (ex 60 (label 63 60))))
  apply Seq.deny b.weak
  let t := all 60 (neg (label 63 60))
  exact (Seq.top : Seq (t::vacuous 63::allCtx) t).inst I (by decide)

private def existsLabel : Seq allCtx (ex 60 (label 63 60)) := by
  have h : Seq allCtx input := Seq.top.weak.weak
  have p : Seq allCtx (imp (nat 1) (predAt 1)) :=
    (Seq.mp.liftTree predecessors).inst 1 (by decide)
  have n : Seq allCtx (iff (nat 16) (ex 3 (edge Q 16 3))) := h.first.inst 16 (by decide)
  apply Seq.obtainEx (((p.mp h.second.first.first).spec.mp Seq.top.weak).mp notZero) _
    (fresh (by decide)) (by decide)
  let Γ := prev 16 63 1::allCtx
  have a : Seq Γ (prev 16 63 1) := Seq.top
  apply Seq.obtainEx (n.first.weak.mp a.second.first) _ (fresh (by decide)) (by decide)
  let Δ := edge Q 16 3::Γ
  have e : Seq Δ (entry 16 63 3) := Seq.pair a.first.weak (Seq.pair a.second.second.weak Seq.top)
  have k : Seq Δ (label 63 3) := (Seq.witness 16 e).weak.intro
  apply Seq.deny k.weak
  let t := all 60 (neg (label 63 60))
  exact (Seq.top : Seq (t::Δ) t).inst 3 (by decide)

private def allLabels : Seq [input] total := by
  apply Seq.gen 63 _ (fresh (by decide))
  apply Seq.intro
  exact Seq.raa existsLabel Seq.top

private def represented (x : Nat) := ex 63 (conj (le 63 1) (label 63 x))
private def ontoCtx := [hit 60,input]

private def unitLabel : Seq (eq 60 I::ontoCtx) (represented 60) := by
  let Γ := eq 60 I::ontoCtx
  have h : Seq Γ input := Seq.top.weak.weak
  have n : Seq Γ (imp (nat 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq Γ (imp (vacuous 0) (le 0 1)) :=
    (n.mp h.second.first.first).first.inst 0 (by decide)
  apply Seq.obtainEx (Seq.ax .empty) _ (fresh (by decide)) (by decide)
  have t : Seq (vacuous 0::Γ) (atZero 0 60) := Seq.pair Seq.top Seq.top.weak
  have r : Seq (vacuous 0::Γ) (conj (le 0 1) (label 0 60)) :=
    Seq.pair (b.weak.mp Seq.top) (Seq.intro (Seq.boom t.weak Seq.top))
  apply Seq.deny r.weak
  let f := all 63 (neg (conj (le 63 1) (label 63 60)))
  exact (Seq.top : Seq (f::vacuous 0::Γ) f).inst 0 (by decide)

private def otherLabel : Seq (neg (eq 60 I)::ontoCtx) (represented 60) := by
  let Γ := neg (eq 60 I)::ontoCtx
  have h : Seq Γ input := Seq.top.weak.weak
  have u := (h.second.second.spec.mp (Seq.top.weak : Seq Γ (hit 60))).mp
    (Seq.top : Seq Γ (neg (eq 60 I)))
  have n : Seq Γ (imp (nat 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq Γ (imp (mem 16 1) (imp (succAt 16 5) (le 5 1))) :=
    (n.mp h.second.first.first).second.spec.inst 5 (by decide)
  have k : Seq Γ (imp (nat 16) (ex 5 (succAt 16 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 16 (by decide)
  have d : Seq Γ (iff (nat 16) (ex 3 (edge Q 16 3))) := h.first.inst 16 (by decide)
  apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
  let Δ := conj (mem 16 1) (edge Q 16 60)::Γ
  have a : Seq Δ (conj (mem 16 1) (edge Q 16 60)) := Seq.top
  have v : Seq Δ (nat 16) := by
    apply d.second.weak.mp
    apply Seq.deny a.second.weak
    let f := all 3 (neg (edge Q 16 3))
    exact (Seq.top : Seq (f::Δ) f).inst 60 (by decide)
  apply Seq.obtainEx (k.weak.mp v) _ (fresh (by decide)) (by decide)
  let Λ := succAt 16 5::Δ
  have z : Seq Λ (entry 16 5 60) := Seq.pair a.first.weak (Seq.pair Seq.top a.second.weak)
  have r : Seq Λ (conj (le 5 1) (label 5 60)) :=
    Seq.pair ((b.weak.mp a.first).weak.mp Seq.top) (Seq.witness 16 z).weak.intro
  apply Seq.deny r.weak
  let f := all 63 (neg (conj (le 63 1) (label 63 60)))
  exact (Seq.top : Seq (f::Λ) f).inst 5 (by decide)

private def surjective : Seq [input] onto := by
  have a : Seq (neg (represented 60)::ontoCtx) (neg (eq 60 I)) :=
    Seq.deny (unitLabel.intro.weak.weak.mp Seq.top) Seq.top.weak
  have b : Seq ontoCtx (represented 60) := Seq.raa (otherLabel.intro.weak.mp a) Seq.top
  exact Seq.gen 60 b.intro (fresh (by decide))

def coverage : Tree (imp Reduction.data (imp Reduction.positive (conj total onto))) := by
  let Γ := [Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have d : Seq Γ input := Seq.pair h.second.second.second.first.second.first
    (Seq.pair Seq.top (((Seq.mp.liftTree OrbitCover.derive).mp h).mp Seq.top))
  exact ((Seq.mp.liftTree (Seq.pair allLabels surjective).intro.proof).mp d).intro.intro.proof

def atUnit := all 63 (all 60 (imp (label 63 60) (iff (vacuous 63) (eq 60 I))))
private def zeroCtx := [label 63 60,Reduction.positive]

private def unitIff : Seq zeroCtx (iff (vacuous 63) (eq 60 I)) := by
  have t : Seq zeroCtx (label 63 60) := Seq.top
  have h : Seq zeroCtx Reduction.positive := Seq.top.weak
  have d : Seq zeroCtx (imp (mem 16 1) (neg (edge Q 16 I))) :=
    h.second.second.inst 16 (by decide)
  have f : Seq (vacuous 63::zeroCtx) (eq 60 I) := by
    let Γ := neg (eq 60 I)::vacuous 63::zeroCtx
    have z : Seq Γ (neg (atZero 63 60)) :=
      Seq.deny (Seq.top : Seq (atZero 63 60::Γ) (atZero 63 60)).second Seq.top.weak
    have k : Seq Γ (neg (entry 16 63 60)) := by
      have a : Seq (entry 16 63 60::Γ) (entry 16 63 60) := Seq.top
      have e : Seq (entry 16 63 60::Γ) (iff (mem 16 63) (le 16 16)) :=
        a.second.first.inst 16 (by decide)
      have n : Seq Γ (neg (mem 16 63)) :=
        (Seq.top.weak : Seq Γ (vacuous 63)).inst 16 (by decide)
      exact Seq.deny (e.second.mp (Seq.intro (Seq.ax (.refl 16)))) n.weak
    exact Seq.raa (Seq.gen 16 k (fresh (by decide))) (t.weak.weak.mp z)
  have g : Seq (eq 60 I::zeroCtx) (vacuous 63) := by
    let Γ := neg (vacuous 63)::eq 60 I::zeroCtx
    have z : Seq Γ (neg (atZero 63 60)) :=
      Seq.deny (Seq.top : Seq (atZero 63 60::Γ) (atZero 63 60)).first Seq.top.weak
    have k : Seq Γ (neg (entry 16 63 60)) := by
      let Δ := entry 16 63 60::Γ
      have a : Seq Δ (entry 16 63 60) := Seq.top
      have u : Seq Δ (edge Q 16 I) :=
        eqMove (Seq.top.weak.weak : Seq Δ (eq 60 I)) a.second.second (by decide)
      exact Seq.deny u (d.weak.weak.weak.mp a.first)
    exact Seq.raa (Seq.gen 16 k (fresh (by decide))) (t.weak.weak.mp z)
  exact Seq.pair f.intro g.intro

def isZero : Tree (imp Reduction.positive atUnit) := by
  have k := Seq.gen 60 unitIff.intro (fresh (by decide))
  exact (Seq.gen 63 k (fresh (by decide))).intro.proof

private def nonzero (i x : Nat) := conj (label i x) (neg (eq x I))

private def readOther : Tree (all 63 (all 60 (imp (nonzero 63 60) (positive 63 60)))) := by
  let Γ := [nonzero 63 60]
  have p : Seq Γ (nonzero 63 60) := Seq.top
  have n : Seq Γ (neg (atZero 63 60)) :=
    Seq.deny (Seq.top : Seq (atZero 63 60::Γ) (atZero 63 60)).second p.second.weak
  exact Tree.generalize 63 (Tree.generalize 60 (p.first.mp n).intro.proof)

private def renameEntry : Tree (all 63 (all 60 (imp (positive 63 60) (ex 17 (entry 17 63 60))))) := by
  have p : Seq [positive 63 60] (positive 63 60) := Seq.top
  have r : Seq [positive 63 60] (ex 17 (entry 17 63 60)) := by
    apply Seq.deny _ p.weak
    let t := all 17 (neg (entry 17 63 60))
    have h : Seq [t,positive 63 60] t := Seq.top
    exact Seq.gen 16 (h.inst 16 (by decide)) (fresh (by decide))
  exact Tree.generalize 63 (Tree.generalize 60 r.intro.proof)

private def inverseData := conj OrbitInjective.injective atUnit
private def target := [label 64 60,label 63 60,inverseData]
private def nonunitCtx := neg (eq 60 I)::target

private def sameLabel : Seq nonunitCtx (eq 63 64) := by
  have n : Seq nonunitCtx (neg (eq 60 I)) := Seq.top
  have a : Seq nonunitCtx (label 63 60) := Seq.top.weak.weak
  have b : Seq nonunitCtx (label 64 60) := Seq.top.weak
  have d : Seq nonunitCtx inverseData := Seq.top.weak.weak.weak
  have t : Seq nonunitCtx (imp (nonzero 64 60) (positive 64 60)) :=
    ((Seq.mp.liftTree readOther).inst 64 (by decide)).spec
  have k : Seq nonunitCtx (imp (positive 64 60) (ex 17 (entry 17 64 60))) :=
    ((Seq.mp.liftTree renameEntry).inst 64 (by decide)).spec
  have y := k.mp (t.mp (Seq.pair b n))
  have x := (Seq.mp.liftTree readOther).spec.spec.mp (Seq.pair a n)
  have g : Seq nonunitCtx (imp (le 16 1) (imp (le 17 1)
      (imp (edge Q 16 60) (imp (edge Q 17 60) (eq 16 17))))) :=
    ((d.first.inst 16 (by decide)).inst 17 (by decide)).spec
  have z := Tree.generalize 4 (Tree.generalize 8 (Tree.generalize 5 succUnique))
  have u : Seq nonunitCtx (imp (succAt 17 63) (imp (succAt 17 64) (eq 63 64))) :=
    (((Seq.mp.liftTree z).inst 17 (by decide)).inst 63 (by decide)).inst 64 (by decide)
  apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
  let Γ := entry 17 64 60::entry 16 63 60::nonunitCtx
  have e : Seq Γ (entry 16 63 60) := Seq.top.weak
  have f : Seq Γ (entry 17 64 60) := Seq.top
  have m : Seq Γ (le 16 1) := Seq.intro (Seq.boom e.first.weak Seq.top)
  have l : Seq Γ (le 17 1) := Seq.intro (Seq.boom f.first.weak Seq.top)
  have r := (((g.weak.weak.mp m).mp l).mp e.second.second).mp f.second.second
  have s : Seq Γ (succAt 17 63) := eqMove r e.second.first (by decide)
  exact (u.weak.weak.mp s).mp f.second.first

private def inverse : Tree (imp inverseData unique) := by
  have h : Seq target inverseData := Seq.top.weak.weak
  have a : Seq target (label 63 60) := Seq.top.weak
  have b : Seq target (label 64 60) := Seq.top
  have y : Seq target (imp (label 64 60) (iff (vacuous 64) (eq 60 I))) :=
    (h.second.inst 64 (by decide)).spec
  have k : Seq target (imp (vacuous 63) (imp (vacuous 64) (eq 63 64))) :=
    ((Seq.mp.liftTree (Tree.generalize 8 (Tree.generalize 4 emptyUnique))).inst 63
      (by decide)).inst 64 (by decide)
  have f : Seq (eq 60 I::target) (eq 63 64) :=
    (k.weak.mp ((h.second.spec.spec.mp a).second.weak.mp Seq.top)).mp
      ((y.mp b).second.weak.mp Seq.top)
  have w : Seq (neg (eq 63 64)::target) (neg (eq 60 I)) :=
    Seq.deny (f.intro.weak.weak.mp Seq.top) Seq.top.weak
  have r : Seq target (eq 63 64) := Seq.raa (sameLabel.intro.weak.mp w) Seq.top
  have u := Seq.gen 64 r.intro.intro (fresh (by decide))
  have v := Seq.gen 63 u (fresh (by decide))
  exact (Seq.gen 60 v (fresh (by decide))).intro.proof

private def duo (i : Nat) := all 3 (iff (mem 3 i) (imp (neg (eq 3 16)) (eq 3 17)))
private def bad := conj (mem 16 17) (mem 17 16)
private def both := [duo 18,bad]

private def cycleConflict : Seq both (neg (memberMin 18)) := by
  let Γ := memberMin 18::both
  have m : Seq Γ (memberMin 18) := Seq.top
  have p : Seq Γ (duo 18) := Seq.top.weak
  have a : Seq Γ bad := Seq.top.weak.weak
  have x : Seq Γ (iff (mem 16 18) (imp (neg (eq 16 16)) (eq 16 17))) := p.inst 16 (by decide)
  have y : Seq Γ (iff (mem 17 18) (imp (neg (eq 17 16)) (eq 17 17))) := p.inst 17 (by decide)
  have v : Seq Γ (iff (mem 1 18) (imp (neg (eq 1 16)) (eq 1 17))) := p.inst 1 (by decide)
  have u : Seq Γ (mem 16 18) :=
    x.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 16)) Seq.top))
  have w : Seq Γ (mem 17 18) := y.second.mp (Seq.intro (Seq.ax (.refl 17)))
  have d : Seq Γ (imp (mem 16 1) (neg (mem 16 18))) := m.second.inst 16 (by decide)
  have e : Seq Γ (imp (mem 17 1) (neg (mem 17 18))) := m.second.inst 17 (by decide)
  have b : Seq Γ (neg (mem 16 1)) := Seq.deny u.weak (d.weak.mp Seq.top)
  have c : Seq Γ (neg (mem 17 1)) := Seq.deny w.weak (e.weak.mp Seq.top)
  have f : Seq (eq 1 16::Γ) (neg (mem 17 16)) :=
    eqMove (Seq.top : Seq (eq 1 16::Γ) (eq 1 16)) c.weak (by decide)
  have g := (v.first.mp m.first).mp (Seq.deny a.second.weak f)
  have t : Seq Γ (neg (mem 16 17)) := eqMove g b (by decide)
  exact Seq.deny a.first t

private def noCycle : Tree (neg bad) := by
  have p : Seq both (duo 18) := Seq.top
  have x : Seq both (iff (mem 17 18) (imp (neg (eq 17 16)) (eq 17 17))) := p.inst 17 (by decide)
  have w : Seq both (mem 17 18) := x.second.mp (Seq.intro (Seq.ax (.refl 17)))
  have b : Seq both (neg (vacuous 18)) := by
    apply Seq.deny w.weak
    exact (Seq.top : Seq (vacuous 18::both) (vacuous 18)).inst 17 (by decide)
  have n : Seq [bad] (neg (duo 18)) :=
    Seq.deny (Seq.gen 1 cycleConflict (fresh (by decide))) ((foundationAt 18 (by decide)).mp b)
  have d : Seq [bad] (ex 2 (duo 2)) :=
    ((Seq.ax .pair).inst 16 (by decide)).inst 17 (by decide)
  have e : Seq [bad] (all 2 (neg (duo 2))) := by
    have t : Seq [bad] (neg (duo 2)) :=
      (Seq.gen 18 n (fresh (by decide))).inst 2 (by decide)
    exact Seq.gen 2 t (fresh (by decide))
  exact (Seq.deny e d).proof

def predecessor : Tree (imp (succAt 16 63) (imp (succAt 17 63) (eq 16 17))) := by
  let Γ := [neg (eq 16 17),succAt 17 63,succAt 16 63]
  have s : Seq Γ (succAt 16 63) := Seq.top.weak.weak
  have t : Seq Γ (succAt 17 63) := Seq.top.weak
  have n : Seq Γ (neg (eq 16 17)) := Seq.top
  have a : Seq Γ (iff (mem 16 63) (le 16 16)) := s.inst 16 (by decide)
  have b : Seq Γ (iff (mem 17 63) (le 17 17)) := t.inst 17 (by decide)
  have x : Seq Γ (iff (mem 16 63) (le 16 17)) := t.inst 16 (by decide)
  have y : Seq Γ (iff (mem 17 63) (le 17 16)) := s.inst 17 (by decide)
  have p := x.first.mp (a.second.mp (Seq.intro (Seq.ax (.refl 16))))
  have q := y.first.mp (b.second.mp (Seq.intro (Seq.ax (.refl 17))))
  have i : Seq Γ (mem 16 17) := Seq.raa (p.weak.mp Seq.top) n.weak
  have j : Seq Γ (mem 17 16) := by
    have v : Seq (neg (mem 17 16)::Γ) (neg (eq 16 16)) :=
      eqMove (q.weak.mp Seq.top) n.weak (by decide)
    exact Seq.raa (Seq.ax (.refl 16)) v
  have f : Seq [succAt 17 63,succAt 16 63] (eq 16 17) :=
    Seq.raa (Seq.pair i j) (Seq.mp.liftTree noCycle)
  exact f.intro.intro.proof

private def forward := conj LeftGraph.single atUnit
private def args := [label 63 61,label 63 60,forward]
private def posCtx := neg (vacuous 63)::args

private def sameValue : Seq posCtx (eq 60 61) := by
  have n : Seq posCtx (neg (vacuous 63)) := Seq.top
  have a : Seq posCtx (label 63 60) := Seq.top.weak.weak
  have b : Seq posCtx (label 63 61) := Seq.top.weak
  have h : Seq posCtx forward := Seq.top.weak.weak.weak
  have x : Seq posCtx (positive 63 60) :=
    a.mp (Seq.deny (Seq.top : Seq (atZero 63 60::posCtx) (atZero 63 60)).first n.weak)
  have t : Seq posCtx (imp (positive 63 61) (ex 17 (entry 17 63 61))) :=
    (Seq.mp.liftTree renameEntry).spec.inst 61 (by decide)
  have y : Seq posCtx (ex 17 (entry 17 63 61)) :=
    t.mp (b.mp (Seq.deny (Seq.top : Seq (atZero 63 61::posCtx) (atZero 63 61)).first n.weak))
  have f : Seq posCtx (imp (edge Q 17 60) (imp (edge Q 17 61) (eq 60 61))) :=
    ((h.first.inst 17 (by decide)).inst 60 (by decide)).inst 61 (by decide)
  apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
  let Γ := entry 17 63 61::entry 16 63 60::posCtx
  have p : Seq Γ (entry 16 63 60) := Seq.top.weak
  have q : Seq Γ (entry 17 63 61) := Seq.top
  have d := ((Seq.mp.liftTree predecessor).mp p.second.first).mp q.second.first
  have e : Seq Γ (edge Q 17 60) := eqMove d p.second.second (by decide)
  exact (f.weak.weak.mp e).mp q.second.second

private def function : Tree (imp forward single) := by
  have a : Seq args (label 63 60) := Seq.top.weak
  have b : Seq args (label 63 61) := Seq.top
  have h : Seq args forward := Seq.top.weak.weak
  have t : Seq args (imp (label 63 61) (iff (vacuous 63) (eq 61 I))) :=
    h.second.spec.inst 61 (by decide)
  let Γ := neg (eq 60 61)::args
  have n : Seq Γ (neg (vacuous 63)) := by
    let Δ := vacuous 63::Γ
    have p : Seq Δ (eq 60 I) := (h.second.spec.spec.mp a).first.weak.weak.mp Seq.top
    have q : Seq Δ (eq 61 I) := (t.mp b).first.weak.weak.mp Seq.top
    have f : Seq Δ (neg (eq 60 I)) :=
      eqMove q (Seq.top.weak : Seq Δ (neg (eq 60 61))) (by decide)
    exact Seq.deny p f
  have e : Seq args (eq 60 61) := Seq.raa (sameValue.intro.weak.mp n) Seq.top
  have z := Seq.gen 61 e.intro.intro (fresh (by decide))
  have u := Seq.gen 60 z (fresh (by decide))
  exact (Seq.gen 63 u (fresh (by decide))).intro.proof

def derive : Tree (imp Reduction.data (imp Reduction.positive laws)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have d : Seq Γ Reduction.data := Seq.top.weak
  have s : Seq Γ Reduction.positive := Seq.top
  have a := ((Seq.mp.liftTree coverage).mp d).mp s
  have k := (Seq.mp.liftTree isZero).mp s
  have t := ((Seq.mp.liftTree OrbitInjective.derive).mp d).mp s
  have f := ((Seq.mp.liftTree LeftGraph.derive).mp d).second.second.first
  have v := (Seq.mp.liftTree function).mp (Seq.pair f k)
  have w := (Seq.mp.liftTree inverse).mp (Seq.pair t k)
  exact (Seq.pair a.first (Seq.pair a.second (Seq.pair v w))).intro.intro.proof

end LTF.C.Hilbert.Readout.Coordinates
