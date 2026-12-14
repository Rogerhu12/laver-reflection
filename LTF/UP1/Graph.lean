import LTF.U1.Orbit
import LTF.C.PairEnvelope
import LTF.C.SlotPair

/-! A bounded relation graph in the pure ZF calculus. Separate the required
Kuratowski pairs from the double power of the carrier. In the forward
direction both coordinates are recovered by injectivity. -/
namespace LTF.UP1.Graph
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge)
open Stage (elt carrier)
open Ordered (op)
open EntryCanon (query)
open PairEnvelope (cover)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def powers := conj (cover carrier 61) (cover 61 62)
private def powerAt (a b : Nat) := all 55 (iff (mem 55 b) (RankRule.sub 55 a))

private def getPowers : Tree (ex 61 (ex 62 powers)) := by
  have a : Seq [] (ex 61 (powerAt carrier 61)) :=
    Alpha.convert ((Seq.ax .power).inst carrier (by decide)) (by decide)
  have b : Seq [] (ex 62 (powerAt 61 62)) :=
    Alpha.convert ((Seq.ax .power).inst 61 (by decide)) (by decide)
  have d : Seq [] (ex 61 (ex 62 powers)) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    let Γ := [powerAt 61 62,powerAt carrier 61]
    have l : Seq Γ (powerAt carrier 61) := Seq.top.weak
    have r : Seq Γ (powerAt 61 62) := Seq.top
    exact Seq.witness 61 (Seq.witness 62 (Seq.pair
      (Seq.gen 55 l.spec.second (fresh (by decide)))
      (Seq.gen 55 r.spec.second (fresh (by decide)))))
  exact d.proof

private def pairBound : Tree (imp powers (imp (conj (elt 100) (elt 102))
    (imp (op 16 100 102) (mem 16 62)))) := by
  let t := Tree.generalize 60 (Tree.generalize 37 (Tree.generalize 38
    (Tree.generalize 34 PairEnvelope.boundPair)))
  have d : Seq [] (imp powers (imp (conj (elt 100) (elt 102))
      (imp (op 16 100 102) (mem 16 62)))) :=
    ((((Seq.mp.liftTree t).inst carrier (by decide)).inst 100 (by decide)).inst
      102 (by decide)).inst 16 (by decide)
  exact d.proof

private def pair : Tree (ex 16 (op 16 100 102)) := by
  let t := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have u : Seq [] (ex 30 (op 30 100 102)) :=
    ((Seq.mp.liftTree t).inst 100 (by decide)).inst 102 (by decide)
  have d : Seq [] (ex 16 (op 16 100 102)) := Alpha.convert u (by decide)
  exact d.proof

private def identify : Tree (imp (op 16 90 91) (imp (op 16 100 102)
    (conj (eq 90 100) (eq 91 102)))) := by
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have d : Seq [] (imp (op 16 90 91) (imp (op 16 100 102)
      (conj (eq 90 100) (eq 91 102)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide)).inst 90 (by decide)).inst
      91 (by decide)).inst 100 (by decide)).inst 102 (by decide)
  exact d.proof

private def canonical : Tree (iff (query 112 100 102) (edge 112 100 102)) := by
  let t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have d : Seq [] (iff (query 112 100 102) (edge 112 100 102)) :=
    (((Seq.mp.liftTree t).inst 112 (by decide)).inst 100 (by decide)).inst 102 (by decide)
  exact d.proof

abbrev Relation := Nat → Nat → Formula
def cell (p : Relation) (x y : Nat) := conj (elt x) (conj (elt y) (p x y))
def specification (p : Relation) (f : Nat) :=
  all 100 (all 102 (iff (edge f 100 102) (cell p 100 102)))

def entry (p : Relation) (q x y : Nat) := conj (op q x y) (cell p x y)
def select (p : Relation) (q : Nat) := ex 90 (ex 91 (entry p q 90 91))
def cutAt (p : Relation) (q : Nat) := iff (mem q 112) (conj (mem q 62) (select p q))
def cut (p : Relation) := all 0 (cutAt p 0)
def matrix (p : Relation) := ex (select p 0).subset (select p 0).defining

/-- All fields concern capture-free substitution of names. For concrete
relations use `by constructor <;> first | rfl | decide`. -/
structure Names (p : Relation) : Prop where
  specialize : (matrix p).allowed (select p 0).domain 62 = true
  result : (matrix p).change (select p 0).domain 62 =
    ex (select p 0).subset ((cut p).change 112 (select p 0).subset)
  rename : (cut p).allowed 112 (select p 0).subset = true
  free : (all 112 (neg (cut p))).occurs (select p 0).subset = false
  atPair : (cutAt p 0).allowed 0 16 = true
  atPairEq : (cutAt p 0).change 0 16 = cutAt p 16
  first : (ex 91 (entry p 16 90 91)).allowed 90 100 = true
  firstEq : (ex 91 (entry p 16 90 91)).change 90 100 = ex 91 (entry p 16 100 91)
  second : (entry p 16 100 91).allowed 91 102 = true
  secondEq : (entry p 16 100 91).change 91 102 = entry p 16 100 102
  left : (cell p 90 91).allowed 90 100 = true
  leftEq : (cell p 90 91).change 90 100 = cell p 100 91
  right : (cell p 100 91).allowed 91 102 = true
  rightEq : (cell p 100 91).change 91 102 = cell p 100 102
  cut16 : (cut p).occurs 16 = false
  cell16 : (cell p 100 102).occurs 16 = false
  cut90 : (cut p).occurs 90 = false
  cut91 : (cut p).occurs 91 = false
  cell90 : (cell p 100 102).occurs 90 = false
  cell91 : (cell p 100 102).occurs 91 = false
  cut100 : (cut p).occurs 100 = false
  cut102 : (cut p).occurs 102 = false
  out61 : (ex 112 (specification p 112)).occurs 61 = false
  out62 : (ex 112 (specification p 112)).occurs 62 = false

variable {p : Relation}

private def separateGraph (h : Names p) : Tree (ex 112 (cut p)) := by
  let a := select p 0
  let s := all a.domain (matrix p)
  have d : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation a))⟩
  have u : Seq [] ((matrix p).change (select p 0).domain 62) := d.inst 62 h.specialize
  rw [h.result] at u
  let n := all 112 (neg (cut p))
  have z : Seq [n] n := Seq.top
  have f : Fresh a.subset [n] := Fresh.cons (by simp [Fresh]) h.free
  have b : Seq [] (ex 112 (cut p)) := Seq.deny (Seq.gen a.subset
    (z.inst a.subset h.rename) f) u.weak
  exact b.proof

private def lookup {Γ : List Formula} (h : Names p) (d : Seq Γ (cut p)) :
    Seq Γ (cutAt p 16) := by
  have t : Seq Γ ((cutAt p 0).change 0 16) := d.inst 16 h.atPair
  rw [h.atPairEq] at t
  exact t

private def recover (h : Names p) : Tree (imp (cut p)
    (imp (edge 112 100 102) (cell p 100 102))) := by
  let e := edge 112 100 102
  let q := conj (mem 16 112) (op 16 100 102)
  let Γ := [e,cut p]
  have d : Seq Γ (cut p) := Seq.top.weak
  have a : Seq Γ (query 112 100 102) := (Seq.mp.liftTree canonical).second.mp Seq.top
  have u : Seq Γ (cell p 100 102) := by
    have f16 : Fresh 16 Γ := Fresh.cons (Fresh.cons (by simp [Fresh]) h.cut16) (by decide)
    apply Seq.obtainEx a _ f16 h.cell16
    have w : Seq (q::Γ) q := Seq.top
    have b := ((lookup h d).first.weak.mp w.first).second
    have f90 : Fresh 90 (q::Γ) :=
      Fresh.cons (Fresh.cons (Fresh.cons (by simp [Fresh]) h.cut90) (by decide)) (by decide)
    have f91 : Fresh 91 (q::Γ) :=
      Fresh.cons (Fresh.cons (Fresh.cons (by simp [Fresh]) h.cut91) (by decide)) (by decide)
    apply Seq.obtainEx b _ f90 h.cell90
    have c : Seq (ex 91 (entry p 16 90 91)::q::Γ) (ex 91 (entry p 16 90 91)) := Seq.top
    apply Seq.obtainEx c _ (f91.cons (by simp [ex,occurs])) h.cell91
    let Δ := entry p 16 90 91 :: ex 91 (entry p 16 90 91) :: q :: Γ
    have v : Seq Δ (entry p 16 90 91) := Seq.top
    have m := ((Seq.mp.liftTree identify).mp v.first).mp w.second.weak.weak
    have l := eqMove m.first v.second h.left
    rw [h.leftEq] at l
    have r := eqMove m.second l h.right
    rw [h.rightEq] at r
    exact r
  exact u.intro.intro.proof

private def selectPair {Γ : List Formula} (h : Names p)
    (d : Seq Γ (entry p 16 100 102)) : Seq Γ (select p 16) := by
  have v : Seq Γ (ex 91 (entry p 16 100 91)) := by
    apply Seq.deny d.weak
    have n : Seq (all 91 (neg (entry p 16 100 91))::Γ)
        (all 91 (neg (entry p 16 100 91))) := Seq.top
    have a : Seq _ (neg ((entry p 16 100 91).change 91 102)) := n.inst 102 h.second
    rw [h.secondEq] at a
    exact a
  apply Seq.deny v.weak
  let s := ex 91 (entry p 16 90 91)
  have n : Seq (all 90 (neg s)::Γ) (all 90 (neg s)) := Seq.top
  have a : Seq _ (neg ((ex 91 (entry p 16 90 91)).change 90 100)) := n.inst 100 h.first
  rw [h.firstEq] at a
  exact a

private def insertPair (h : Names p) : Tree (imp powers (imp (cut p)
    (imp (cell p 100 102) (edge 112 100 102)))) := by
  let Γ := [cell p 100 102,cut p,powers]
  have d : Seq Γ (cut p) := Seq.top.weak
  have w : Seq Γ (cell p 100 102) := Seq.top
  have b := ((Seq.mp.liftTree pairBound).mp (Seq.top.weak.weak : Seq Γ powers)).mp
    (Seq.pair w.first w.second.first)
  have a : Seq Γ (query 112 100 102) := by
    apply Seq.obtainEx (Seq.mp.liftTree pair) _
      (((fresh (i := 16) (Γ := [powers]) (by decide)).cons h.cut16).cons h.cell16) (by decide)
    have t : Seq (op 16 100 102::Γ) (op 16 100 102) := Seq.top
    have r := selectPair h (Seq.pair t w.weak)
    exact Seq.witness 16 (Seq.pair ((lookup h d).second.weak.mp (Seq.pair (b.weak.mp t) r)) t)
  exact ((Seq.mp.liftTree canonical).first.mp a).intro.intro.intro.proof

def existsGraph (p : Relation) (h : Names p) : Tree (ex 112 (specification p 112)) := by
  let Γ := [cut p,powers]
  have a : Seq Γ (cut p) := Seq.top
  have b : Seq Γ powers := Seq.top.weak
  have s : Seq Γ (specification p 112) := by
    apply Seq.gen 100 _ ((fresh (i := 100) (Γ := [powers]) (by decide)).cons h.cut100)
    apply Seq.gen 102 _ ((fresh (i := 102) (Γ := [powers]) (by decide)).cons h.cut102)
    exact Seq.pair ((Seq.mp.liftTree (recover h)).mp a)
      (((Seq.mp.liftTree (insertPair h)).mp b).mp a)
  have r : Seq [powers] (ex 112 (specification p 112)) :=
    Seq.obtainEx (Seq.mp.liftTree (separateGraph h)) (Seq.witness 112 s)
      (fresh (by decide)) (by simp [ex,occurs])
  have u : Seq [] (ex 112 (specification p 112)) := by
    apply Seq.obtainEx (Seq.mp.liftTree getPowers) _ (fresh (by decide)) h.out61
    exact Seq.obtainEx Seq.top (r.intro.weak.weak.mp Seq.top) (fresh (by decide)) h.out62
  exact u.proof

end LTF.UP1.Graph
