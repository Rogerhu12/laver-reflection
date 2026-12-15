import LTF.UG2.Layers
import LTF.UG2.Extension

/-! Read the identity trace at arbitrary inputs, including the two
domain tests that are implicit when starting with Height.describes. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (carrierData identity)
open LTF.U1.Junk (clearSlots)
open Height (memberOfValue inSquare D tests describes cell clean)
open Descent (edge I)
open EntryCanon (query)
open Extension (align)
set_option maxRecDepth 8192

private def readSource := conj identity (describes D I 92)

private def fixAt : Rule identity (imp (mem 15 D) (all 18
    (imp (edge 92 15 18) (eq 18 15)))) := by
  let Γ := [mem 15 D,identity]
  have h : Seq Γ identity := Seq.top.weak
  have a : Seq Γ (Coordinate.total 92 D) := align h.first.second (by decide +kernel)
  have b : Seq Γ (imp (Coordinate.total 92 D) (Coordinate.single 92 D)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 92 (by decide +kernel)).inst D (by decide +kernel)
  have v : Seq Γ (imp (mem 15 D) (Coordinate.singleAt 92 15)) := (b.mp a).inst 15 (by decide +kernel)
  have e : Seq Γ (imp (mem 15 D) (edge 92 15 15)) := h.second.inst 15 (by decide +kernel)
  have p : Seq Γ (iff (query 92 15 15) (edge 92 15 15)) :=
    (((Seq.mp.liftTree (Tree.generalize 20 (Tree.generalize 21
      (Tree.generalize 22 EntryCanon.canonical)))).inst 92 (by decide +kernel)).inst 15
      (by decide +kernel)).inst 15 (by decide +kernel)
  have q : Seq Γ (iff (query 92 15 39) (edge 92 15 39)) :=
    (((Seq.mp.liftTree (Tree.generalize 20 (Tree.generalize 21
      (Tree.generalize 22 EntryCanon.canonical)))).inst 92 (by decide +kernel)).inst 15
      (by decide +kernel)).inst 39 (by decide +kernel)
  have u : Seq Γ (imp (query 92 15 39) (imp (query 92 15 15) (eq 39 15))) :=
    (v.mp Seq.top).spec.inst 15 (by decide +kernel)
  have k := p.second.mp (e.mp Seq.top)
  have r := Seq.gen 39 (Seq.intro ((u.weak.mp (q.second.weak.mp Seq.top)).mp k.weak))
    (clearSlots (by decide +kernel))
  have z : Seq Γ (all 18 (imp (edge 92 15 18) (eq 18 15))) := align r (by decide +kernel)
  exact z.intro.intro.proof

private def readSquare : Rule readSource (tests D (iff (cell I) (mem 16 15))) := by
  let Γ := [inSquare D,readSource]
  have h : Seq Γ readSource := Seq.top.weak
  have m : Seq Γ (inSquare D) := Seq.top
  have e : Seq Γ (imp (mem 15 D) (edge 92 15 15)) := h.first.second.inst 15 (by decide +kernel)
  have d := h.second.spec.spec.mp m
  have u := ((Seq.mp.liftTree fixAt).mp h.first).mp m.first
  have j : Seq Γ (iff (cell I) (mem 16 15)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx (d.first.weak.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
      let Δ := conj (edge 92 15 18) (mem 16 18)::cell I::Γ
      have v : Seq Δ (conj (edge 92 15 18) (mem 16 18)) := Seq.top
      exact eqMove (u.spec.weak.weak.mp v.first) v.second rfl
    · apply Seq.intro
      apply d.second.weak.mp
      let Δ := mem 16 15::Γ
      let p := all 18 (neg (conj (edge 92 15 18) (mem 16 18)))
      have n : Seq (p::Δ) p := Seq.top
      have r : Seq Δ (conj (edge 92 15 15) (mem 16 15)) := Seq.pair (e.mp m.first).weak Seq.top
      exact Seq.deny r.weak (n.inst 15 (by decide +kernel))
  exact (Seq.gen 15 (Seq.gen 16 j.intro (clearSlots (by decide +kernel)))
    (clearSlots (by decide +kernel))).intro.proof

def unitSquare : Rule carrierData (tests D (iff (cell I) (mem 16 15))) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have v : Seq [carrierData] readSource :=
    Seq.pair h.first.first.first.second.first h.second.second.second.second.first.second
  exact ((Seq.mp.liftTree readSquare).mp v).intro.proof

open Ordered (op)

private def injectAt : Rule (op 13 15 16)
    (imp (op 13 122 123) (conj (eq 15 122) (eq 16 123))) := by
  have z : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
      (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
    ⟨.generalize 30 (.generalize 31 (.generalize 32
      (.generalize 33 (.generalize 34 Ordered.inject))))⟩
  exact (((((z.inst 13 (by decide +kernel)).inst 15 (by decide +kernel)).inst 16 (by decide +kernel)).inst 122
    (by decide +kernel)).inst 123 (by decide +kernel)).proof

private def item (f : Nat) := conj (mem 13 f) (op 13 122 123)

private def openCell : Rule (edge 60 122 123) (ex 13 (item 60)) := by
  have a : Seq [edge 60 122 123] (iff (query 60 122 123) (edge 60 122 123)) :=
    (((Seq.mp.liftTree (Tree.generalize 20 (Tree.generalize 21
      (Tree.generalize 22 EntryCanon.canonical)))).inst 60 (by decide +kernel)).inst 122
      (by decide +kernel)).inst 123 (by decide +kernel)
  exact (align (a.second.mp Seq.top) (q := ex 13 (item 60)) (by decide +kernel)).intro.proof

private def domAt : Rule identity (imp (edge 92 122 123) (mem 122 D)) := by
  let Γ := [edge 92 122 123,identity]
  let p := conj (mem 15 D) (op 13 15 16)
  have h : Seq Γ identity := Seq.top.weak
  have c : Seq Γ (imp (edge 92 122 123) (ex 13 (item 92))) :=
    (Seq.mp.liftTree (Tree.generalize 60 openCell)).inst 92 (by decide +kernel)
  have r : Seq Γ (all 13 (imp (mem 13 92) (ex 15 (ex 16 p)))) :=
    align h.first.first (by decide +kernel)
  have d : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx (c.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have w : Seq (item 92::Γ) (item 92) := Seq.top
    apply Seq.obtainEx (r.spec.weak.mp w.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have v : Seq (p::ex 16 p::item 92::Γ) p := Seq.top
    have z := ((Seq.mp.liftTree injectAt).mp v.second).mp w.second.weak.weak
    exact eqMove z.first v.first rfl
  exact d.intro.intro.proof

def idExact : Rule identity (all 110 (all 112 (iff (edge 92 110 112)
    (conj (mem 110 D) (eq 110 112))))) := by
  have h : Seq [identity] identity := Seq.top
  have d := (Seq.mp.liftTree domAt).mp h
  have u : Seq [identity] (imp (mem 122 D) (all 18
      (imp (edge 92 122 18) (eq 18 122)))) :=
    ((Seq.mp.liftTree (Tree.generalize 15 fixAt)).inst 122 (by decide +kernel)).mp h
  have t : Seq [identity] (imp (mem 122 D) (edge 92 122 122)) :=
    h.second.inst 122 (by decide +kernel)
  have k : Seq [identity] (iff (edge 92 122 123) (conj (mem 122 D) (eq 122 123))) := by
    apply Seq.pair
    · apply Seq.intro
      have m := d.weak.mp Seq.top
      have v : Seq [edge 92 122 123,identity] (imp (edge 92 122 123) (eq 123 122)) :=
        (u.weak.mp m).inst 123 (by decide +kernel)
      exact Seq.pair m (((Seq.ax (.classic (eq 122 122) (eq 122 123))).mp
        ((Seq.ax (.eqChange 123 122 (neg (eq 122 123)) rfl)).mp (v.mp Seq.top))).mp
          (Seq.ax (.refl 122)))
    · apply Seq.intro
      let Γ := [conj (mem 122 D) (eq 122 123),identity]
      have e : Seq Γ (conj (mem 122 D) (eq 122 123)) := Seq.top
      have z : Seq Γ (eq 123 122) := by
        exact ((Seq.ax (.classic (eq 123 123) (eq 123 122))).mp
          ((Seq.ax (.eqChange 122 123 (neg (eq 123 122)) rfl)).mp e.second)).mp (Seq.ax (.refl 123))
      exact ((Seq.ax (.classic (edge 92 122 122) (edge 92 122 123))).mp
        ((Seq.ax (.eqChange 123 122 (neg (edge 92 122 123)) (by decide +kernel))).mp z)).mp
          (t.weak.mp e.first)
  have z := Seq.gen 122 (Seq.gen 123 k (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))
  have y : Seq [identity] (all 110 (all 112 (iff (edge 92 110 112)
      (conj (mem 110 D) (eq 110 112))))) := align z (by decide +kernel)
  exact y.intro.proof

def cleanBound : Rule (clean 60) (imp (edge 60 122 123) (conj (mem 122 D) (mem 123 D))) := by
  let Γ := [edge 60 122 123,clean 60]
  let p := conj (inSquare D) (Height.pairAt 13)
  have h : Seq Γ (clean 60) := Seq.top.weak
  have r : Seq Γ (imp (mem 13 60) (ex 15 (ex 16 p))) := h.inst 13 (by decide +kernel)
  have d : Seq Γ (conj (mem 122 D) (mem 123 D)) := by
    have c : Seq Γ (ex 13 (item 60)) := (Seq.mp.liftTree openCell).mp Seq.top
    apply Seq.obtainEx c _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have w : Seq (item 60::Γ) (item 60) := Seq.top
    apply Seq.obtainEx (r.weak.mp w.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have v : Seq (p::ex 16 p::item 60::Γ) p := Seq.top
    have a := (Seq.mp.liftTree Bounds.canonical).mp v.second
    have z := ((Seq.mp.liftTree injectAt).mp a).mp w.second.weak.weak
    exact Seq.pair (eqMove z.first v.first.first rfl) (eqMove z.second v.first.second rfl)
  exact d.intro.intro.proof

def unitRead : Rule carrierData (all 122 (all 123 (iff (edge I 122 123)
    (conj (conj (mem 122 D) (mem 123 D)) (mem 123 122))))) := by
  have h : Seq [carrierData] carrierData := Seq.top
  have a : Seq [carrierData] (imp (clean I)
      (imp (edge I 122 123) (conj (mem 122 D) (mem 123 D)))) :=
    (Seq.mp.liftTree (Tree.generalize 60 cleanBound)).inst I (by decide +kernel)
  have b := a.mp h.second.second.second.second.first.first
  have u : Seq [carrierData] (imp (conj (mem 122 D) (mem 123 D))
      (iff (edge I 122 123) (mem 123 122))) :=
    (((Seq.mp.liftTree unitSquare).mp h).inst 122 (by decide +kernel)).inst 123 (by decide +kernel)
  have r : Seq [carrierData] (iff (edge I 122 123)
      (conj (conj (mem 122 D) (mem 123 D)) (mem 123 122))) := by
    apply Seq.pair
    · have k := b.weak.mp Seq.top
      exact Seq.intro (Seq.pair k ((u.weak.mp k).first.mp Seq.top))
    · exact Seq.intro ((u.weak.mp Seq.top.first).second.mp Seq.top.second)
  exact (Seq.gen 122 (Seq.gen 123 r (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))).intro.proof

end LTF.UG2
