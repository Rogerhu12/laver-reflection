import LTF.C.GuardedGeometry
import LTF.C.ColumnSpace

/-! One common bound for pairs whose components belong to different sets. -/
namespace LTF.C.Hilbert.C2.Geometry.MixedSpace
open Formula
open Descent (A)
open EntryCanon (query)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def pair := Restriction.unordered 65 60 A 63
private def unionAt := all 67 (iff (mem 67 64) (ex 66 (conj (mem 66 65) (mem 67 66))))
private def overPair := all 67 (all 66 (imp (mem 66 65) (imp (mem 67 66) (mem 67 64))))
private def square := all 42 (all 43 (imp (conj (mem 42 64) (mem 43 64)) (query 62 42 43)))
def rectangle := all 110 (all 112 (imp (conj (mem 110 60) (mem 112 A)) (query 62 110 112)))

private def unionBound : Tree (ex 64 overPair) := by
  have e : Seq [] (ex 64 unionAt) := Alpha.convert ((Seq.ax .union).inst 65 (by decide)) (by decide)
  have h : Seq [unionAt] unionAt := Seq.top
  have d : Seq [unionAt] overPair := by
    apply Seq.gen 67 _ (fresh (by decide))
    apply Seq.gen 66 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact h.spec.second.weak.weak.mp (Seq.witness 66 (Seq.pair Seq.top.weak Seq.top))
  exact Tree.mp (Stage.liftEx 64 d.intro.proof) e.proof

private def restrictSquare : Seq [square,overPair,pair] rectangle := by
  let Γ := [conj (mem 110 60) (mem 112 A),square,overPair,pair]
  have p : Seq Γ pair := Seq.top.weak.weak.weak
  have b : Seq Γ overPair := Seq.top.weak.weak
  have s : Seq Γ square := Seq.top.weak
  have k : Seq Γ (conj (mem 110 60) (mem 112 A)) := Seq.top
  have l : Seq Γ (iff (mem 60 65) (imp (neg (eq 60 60)) (eq 60 A))) := p.inst 60 (by decide)
  have r : Seq Γ (iff (mem A 65) (imp (neg (eq A 60)) (eq A A))) := p.inst A (by decide)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 60)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl A)))
  have a : Seq Γ (imp (mem 60 65) (imp (mem 110 60) (mem 110 64))) :=
    (b.inst 110 (by decide)).inst 60 (by decide)
  have c : Seq Γ (imp (mem A 65) (imp (mem 112 A) (mem 112 64))) :=
    (b.inst 112 (by decide)).inst A (by decide)
  have t : Seq Γ (imp (conj (mem 110 64) (mem 112 64)) (query 62 110 112)) :=
    (s.inst 110 (by decide)).inst 112 (by decide)
  have u := t.mp (Seq.pair ((a.mp x).mp k.first) ((c.mp y).mp k.second))
  exact Seq.gen 110 (Seq.gen 112 u.intro (fresh (by decide))) (fresh (by decide))

def mixed : Tree (ex 62 rectangle) := by
  have p : Seq [] (ex 65 pair) :=
    Alpha.convert (((Seq.ax .pair).inst 60 (by decide)).inst A (by decide)) (by decide)
  have b : Seq [] (ex 64 overPair) := ⟨unionBound⟩
  have s : Seq [] (ex 62 square) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.build)).inst 64 (by decide)
  have d : Seq [] (ex 62 rectangle) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx s.weak.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 62 restrictSquare
  exact d.proof

#print axioms mixed
end LTF.C.Hilbert.C2.Geometry.MixedSpace
