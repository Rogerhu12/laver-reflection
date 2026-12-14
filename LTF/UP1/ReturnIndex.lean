import LTF.UP1.ProjectedLength
import LTF.UP1.Order

/-! Identify the first return index of the projected graph with the
predecessor of the supplied image length. This uses both minimalities. -/
namespace LTF.UP1.ReturnIndex
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Orbit (Q)
open LTF.U1 LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def input := conj (image 110 111)
  (conj (Composition.equation 112) ((First.limit 14).change Q 112))

private def zeroAt (i : Nat) := ex 152 (conj (edge Q i 152) (edge 110 152 I))
private def limit := conj (Statement.inductiveAtZero.change 0 14)
  (conj (zeroAt 14) (all 2 (imp (mem 2 14) (neg (zeroAt 2)))))
private def atSuccessor := conj (succAt 14 113) (lengthAt (mapped 110) 113)

private def pull : Rule input limit := by
  have h : Seq [input] input := Seq.top
  have f := h.second.second
  have a : Seq [input] (iff (edge 112 14 I) (Composition.link 14 I)) :=
    (h.second.first.inst 14 (by decide)).inst I (by decide)
  have b : Seq [input] (iff (edge 112 2 I) (Composition.link 2 I)) :=
    (h.second.first.inst 2 (by decide)).inst I (by decide)
  have x : Seq [input] (zeroAt 14) := Alpha.convert (a.first.mp f.second.first) (by decide)
  have d : Seq [input] (all 2 (imp (mem 2 14) (neg (zeroAt 2)))) := by
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    let Γ := [zeroAt 2,mem 2 14,input]
    have v : Seq Γ (zeroAt 2) := Seq.top
    have u : Seq Γ (Composition.link 2 I) := Alpha.convert v (by decide)
    exact Seq.deny (b.second.weak.weak.mp u) (f.second.second.spec.weak.mp Seq.top).weak
  exact (Seq.pair f.first (Seq.pair x d)).intro.proof

private def lift : Rule limit (ex 113 atSuccessor) := by
  let t := Tree.generalize 1 (Tree.generalize 130 ProjectedLength.fromLimit)
  have a : Seq [] (imp limit (ex 113 atSuccessor)) :=
    ((Seq.mp.liftTree t).inst 14 (by decide)).inst 110 (by decide)
  exact a.proof

private def compareTo (i : Fin 160) := imp (conj (nat 113) (nat i))
  (imp (neg (mem i.val 113)) (le 113 i.val))

private theorem comparisonChange :
    (compareTo 121).change 121 111 = compareTo 111 := by decide +kernel

private def comparison : Tree (compareTo 111) := by
  have h : Seq [] (all 121 (compareTo 121)) :=
    Seq.mp.liftTree (Tree.generalize 121 Order.linear)
  have t : Seq [] ((compareTo 121).change 121 111) := h.inst 111 (by decide +kernel)
  rw [comparisonChange] at t
  exact t.proof

private def unique : Rule (conj (lengthAt (mapped 110) 111) (lengthAt (mapped 110) 113))
    (eq 113 111) := by
  let a := conj (lengthAt (mapped 110) 111) (lengthAt (mapped 110) 113)
  have h : Seq [a] a := Seq.top
  have x := h.first
  have y := h.second
  have m : Seq [a] (imp (mem 113 111) (imp (pos 113) (neg (mapped 110 113)))) :=
    x.second.second.second.inst 113 (by decide)
  have n : Seq [a] (imp (mem 111 113) (imp (pos 111) (neg (mapped 110 111)))) :=
    y.second.second.second.inst 111 (by decide)
  have p : Seq [a] (neg (mem 113 111)) :=
    Seq.deny y.second.second.first.weak ((m.weak.mp Seq.top).mp y.second.first.weak)
  have q : Seq [a] (neg (mem 111 113)) :=
    Seq.deny x.second.second.first.weak ((n.weak.mp Seq.top).mp x.second.first.weak)
  have z : Seq [a] (imp (conj (nat 113) (nat 111))
      (imp (neg (mem 111 113)) (le 113 111))) :=
    Seq.mp.liftTree comparison
  exact (((z.mp (Seq.pair y.first x.first)).mp q).mp p).intro.proof

def derive : Rule input (succAt 14 111) := by
  have h : Seq [input] input := Seq.top
  have t := (Seq.mp.liftTree lift).mp ((Seq.mp.liftTree pull).mp h)
  have v : Seq [input] (succAt 14 111) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have a : Seq [atSuccessor,input] atSuccessor := Seq.top
    have e := (Seq.mp.liftTree unique).mp (Seq.pair h.first.second.weak a.second)
    exact eqMove e a.first (by decide)
  exact v.intro.proof

#check derive
#print axioms derive

end LTF.UP1.ReturnIndex
