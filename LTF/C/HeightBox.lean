import LTF.C.SlotPair
import LTF.C.PairEnvelope
import LTF.C.Stage

/-! A set containing all candidate trace-height pairs.
Neither coordinate set has to belong to the other one's rank level. -/
namespace LTF.C.Hilbert.HeightBox
open Formula
open EntryCanon (query)
open Stage (elt carrier)
open Descent (A)
open RankRule (sub)
open PairEnvelope (cover)
open Ordered (op)

def result := ex 61 (all 47 (all 48
  (imp (conj (elt 47) (mem 48 A)) (query 61 47 48))))

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def coords := conj (elt 47) (mem 48 A)
private def inside := conj (mem 47 59) (mem 48 59)
private def covers := conj (cover 59 60) (cover 60 61)
private def power (x y : Nat) := all 55 (iff (mem 55 y) (sub 55 x))

private def envelope :
    Tree (imp covers (imp inside (imp (op 16 47 48) (mem 16 61)))) := by
  let u := Tree.generalize 60 (Tree.generalize 61 (Tree.generalize 62
    (Tree.generalize 34 (Tree.generalize 37 (Tree.generalize 38 PairEnvelope.boundPair)))))
  have d : Seq [] (imp covers (imp inside (imp (op 16 47 48) (mem 16 61)))) :=
    ((((((Seq.mp.liftTree u).inst 59 (by decide)).inst 60 (by decide)).inst
      61 (by decide)).inst 16 (by decide)).inst 47 (by decide)).inst 48 (by decide)
  exact d.proof

private def made : Tree (ex 16 (op 16 47 48)) := by
  let u := Tree.generalize 31 (Tree.generalize 32 SlotPair.pair)
  have a : Seq [] (ex 30 (op 30 47 48)) :=
    ((Seq.mp.liftTree u).inst 47 (by decide)).inst 48 (by decide)
  have h : Seq [] (ex 16 (op 16 47 48)) := Alpha.convert a (by decide)
  exact h.proof

private def square : Tree (imp covers (imp inside (query 61 47 48))) := by
  let Γ := [inside,covers]
  have p : Seq Γ inside := Seq.top
  have c : Seq Γ covers := Seq.top.weak
  have t := ((Seq.mp.liftTree envelope).mp c).mp p
  have h : Seq Γ (query 61 47 48) := by
    apply Seq.obtainEx (Seq.mp.liftTree made) _ (fr (by decide)) (by decide)
    exact Seq.witness 16 (Seq.pair (t.weak.mp Seq.top) Seq.top)
  exact h.intro.intro.proof

private def doubleton := Restriction.unordered 58 carrier A 19
private def cup := all 16 (iff (mem 16 59)
  (ex 17 (conj (mem 17 58) (mem 16 17))))
private def joined := conj (sub carrier 59) (sub A 59)

private def part : Tree (all 17 (imp cup (imp (mem 17 58) (sub 17 59)))) := by
  let Γ := [mem 17 58,cup]
  have a : Seq Γ (mem 17 58) := Seq.top
  have b : Seq Γ cup := Seq.top.weak
  have h : Seq Γ (imp (mem 16 17) (mem 16 59)) :=
    Seq.intro (b.spec.second.weak.mp (Seq.witness 17 (Seq.pair a.weak Seq.top)))
  exact Tree.generalize 17 (Seq.gen 16 h (fr (by decide))).intro.intro.proof

private def merge : Tree (ex 59 joined) := by
  have p : Seq [] (ex 58 doubleton) :=
    Alpha.convert (((Seq.ax .pair).inst carrier (by decide)).inst A (by decide)) (by decide)
  have u : Seq [doubleton] (ex 59 cup) :=
    Alpha.convert ((Seq.ax .union).inst 58 (by decide)) (by decide)
  have d : Seq [] (ex 59 joined) := by
    apply Seq.obtainEx p _ (fr (by decide)) (by decide)
    apply Seq.obtainEx u _ (fr (by decide)) (by decide)
    let Γ := [cup,doubleton]
    have h : Seq Γ doubleton := Seq.top.weak
    have k : Seq Γ cup := Seq.top
    have a : Seq Γ (mem carrier 58) := (h.inst carrier (by decide)).second.mp
      (Seq.intro (Seq.boom (Seq.ax (.refl carrier)) Seq.top))
    have b : Seq Γ (mem A 58) :=
      (h.inst A (by decide)).second.mp (Seq.intro (Seq.ax (.refl A)))
    have l : Seq Γ (sub carrier 59) :=
      (((Seq.mp.liftTree part).inst carrier (by decide)).mp k).mp a
    have r : Seq Γ (sub A 59) :=
      (((Seq.mp.liftTree part).inst A (by decide)).mp k).mp b
    exact Seq.witness 59 (Seq.pair l r)
  exact d.proof

private def ctx := [power 60 61,power 59 60,joined]

private def collect : Seq ctx result := by
  have a : Seq ctx (power 59 60) := Seq.top.weak
  have b : Seq ctx (power 60 61) := Seq.top
  have j : Seq ctx joined := Seq.top.weak.weak
  have c : Seq ctx covers := Seq.pair
    (Seq.gen 55 a.spec.second (fr (by decide)))
    (Seq.gen 55 b.spec.second (fr (by decide)))
  have l : Seq ctx (imp (elt 47) (mem 47 59)) := j.first.inst 47 (by decide)
  have r : Seq ctx (imp (mem 48 A) (mem 48 59)) := j.second.inst 48 (by decide)
  have p : Seq (coords::ctx) coords := Seq.top
  have h : Seq (coords::ctx) inside := Seq.pair (l.weak.mp p.first) (r.weak.mp p.second)
  have t := ((Seq.mp.liftTree square).mp c.weak).mp h
  have q := Seq.gen 48 t.intro (fr (by decide))
  exact Seq.witness 61 (Seq.gen 47 q (fr (by decide)))

def derive : Tree result := by
  have p : Seq [joined] (ex 60 (power 59 60)) :=
    Alpha.convert ((Seq.ax .power).inst 59 (by decide)) (by decide)
  have q : Seq [power 59 60,joined] (ex 61 (power 60 61)) :=
    Alpha.convert ((Seq.ax .power).inst 60 (by decide)) (by decide)
  have d : Seq [] result := by
    apply Seq.obtainEx (Seq.mp.liftTree merge) _ (fr (by decide)) (by decide)
    apply Seq.obtainEx p _ (fr (by decide)) (by decide)
    exact Seq.obtainEx q collect (fr (by decide)) (by decide)
  exact d.proof

#check derive
#print axioms derive
end LTF.C.Hilbert.HeightBox
