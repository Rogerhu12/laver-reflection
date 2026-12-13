import LTF.UP1.Projection
import LTF.UP1.First

/-! Convert a first hit of the second traversal at b to the exact first
positive return of its translating endomorphism at b+1. -/
namespace LTF.UP1.ProjectedLength
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open Descent (I edge)
open Orbit (Q)
open LTF.U1 LTF.U1.Arithmetic
open Projection (zeroAt iffZero value)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun a => !a.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def N (i : Nat) := inductiveAtZero.change 0 i

def limit := conj (N 1)
  (conj (zeroAt 1) (all 2 (imp (mem 2 1) (neg (zeroAt 2)))))

def firstHit := conj (N 1)
  (conj (value 1) (all 2 (imp (mem 2 1) (neg (value 2)))))

private def transfer : Rule (conj iffZero firstHit) limit := by
  let a := conj iffZero firstHit
  have h : Seq [a] a := Seq.top
  have x : Seq [a] (iff (value 1) (zeroAt 1)) := h.first.inst 1 (by decide)
  have y : Seq [a] (iff (value 2) (zeroAt 2)) := h.first.inst 2 (by decide)
  have m : Seq [a] (all 2 (imp (mem 2 1) (neg (zeroAt 2)))) := by
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.deny (y.second.weak.weak.mp Seq.top)
      (h.second.second.second.spec.weak.mp Seq.top).weak
  exact (Seq.pair h.second.first (Seq.pair (x.first.mp h.second.second.first) m)).intro.proof

private def down (i : Nat) := imp (N i) (imp (mem 151 i) (imp (mem 150 151) (mem 150 i)))

private def descend : Tree (down 1) := by
  let Γ := [mem 150 151,mem 151 131,N 131]
  have r : Seq Γ (imp (N 131) (transitive 131)) :=
    (Seq.mp.liftTree transitiveNatural).inst 131 (by decide)
  have n : Seq Γ (N 131) := Seq.top.weak.weak
  have a : Seq Γ (imp (mem 151 131) (all 2 (imp (mem 2 151) (mem 2 131)))) :=
    (r.mp n).inst 151 (by decide)
  have b : Seq Γ (imp (mem 150 151) (mem 150 131)) :=
    (a.mp Seq.top.weak).inst 150 (by decide)
  have t : Seq [] (all 131 (down 131)) :=
    Seq.mp.liftTree (Tree.generalize 131 (b.mp Seq.top).intro.intro.intro.proof)
  exact (t.inst 1 (by decide)).proof

private def ctx := [succAt 1 113,limit]

private def natural : Seq ctx (nat 113) := by
  have h : Seq ctx limit := Seq.top.weak
  have a : Seq ctx (imp (N 1) (all 5 (imp (succAt 1 5) (N 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 1 (by decide)
  have b : Seq ctx (imp (succAt 1 113) (N 113)) := (a.mp h.first).inst 113 (by decide)
  exact Alpha.convert (b.mp Seq.top) (by decide)

private def positive : Seq ctx (pos 113) := by
  have h : Seq ctx limit := Seq.top.weak
  have s : Seq ctx (succAt 1 113) := Seq.top
  have a : Seq ctx (imp (N 1) (OrbitCover.interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have b : Seq ctx (imp (vacuous 157) (le 157 1)) := (a.mp h.first).first.inst 157 (by decide)
  have m : Seq ctx (iff (mem 157 113) (le 157 1)) := s.inst 157 (by decide)
  have e : Seq ctx (ex 157 (vacuous 157)) := Alpha.convert (Seq.ax .empty) (by decide)
  apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
  exact Seq.witness 157 (Seq.pair Seq.top (m.second.weak.mp (b.weak.mp Seq.top)))

private def returned : Seq ctx (mapped 130 113) := by
  have h : Seq ctx limit := Seq.top.weak
  have s : Seq ctx (succAt 1 113) := Seq.top
  apply Seq.obtainEx h.second.first _ (fresh (by decide)) (by decide)
  let c := conj (edge Q 1 152) (edge 130 152 I)
  have w : Seq (c::ctx) c := Seq.top
  have d : Seq (c::ctx) (ex 150 (conj (succAt 150 113) (edge Q 150 152))) := by
    apply Seq.deny (Seq.pair s.weak w.first).weak
    let n := all 150 (neg (conj (succAt 150 113) (edge Q 150 152)))
    have u : Seq (n::c::ctx) n := Seq.top
    exact u.inst 1 (by decide)
  exact Seq.witness 152 (Seq.pair d.weak.intro w.second)

private def less : Rule (conj (N 1) (succAt 1 113))
    (imp (mem 151 113) (imp (succAt 150 151) (mem 150 1))) := by
  let a := conj (N 1) (succAt 1 113)
  let Γ := [succAt 150 151,mem 151 113,a]
  have h : Seq Γ a := Seq.top.weak.weak
  have p : Seq Γ (succAt 150 151) := Seq.top
  have s : Seq Γ (iff (mem 150 151) (le 150 150)) := p.inst 150 (by decide)
  have k := s.second.mp (Seq.intro (Seq.ax (.refl 150)))
  have l : Seq Γ (iff (mem 151 113) (le 151 1)) := h.second.inst 151 (by decide)
  have b := l.first.mp (Seq.top.weak : Seq Γ (mem 151 113))
  have u := (Seq.mp.liftTree descend).mp h.first
  let Δ := neg (mem 150 1)::Γ
  have n : Seq Δ (neg (mem 151 1)) :=
    Seq.deny ((u.weak.weak.mp Seq.top).mp k.weak.weak) Seq.top.weak
  have w : Seq Δ (mem 150 1) := eqMove (b.weak.mp n) k.weak rfl
  exact (Seq.raa w Seq.top).intro.intro.intro.proof

private def nonempty : Rule (pos 151) (neg (vacuous 151)) := by
  have h : Seq [pos 151] (pos 151) := Seq.top
  have d : Seq [pos 151] (neg (vacuous 151)) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    let a := conj (vacuous 157) (mem 157 151)
    have w : Seq [a,pos 151] a := Seq.top
    apply Seq.deny w.second.weak
    exact (Seq.top : Seq [vacuous 151,a,pos 151] (vacuous 151)).inst 157 (by decide)
  exact d.intro.proof

private def minimal : Seq ctx (all 151 (imp (mem 151 113)
    (imp (pos 151) (neg (mapped 130 151))))) := by
  let Γ := pos 151::mem 151 113::ctx
  have b : Seq Γ limit := Seq.top.weak.weak.weak
  have l : Seq Γ (imp (mem 150 1) (neg (zeroAt 150))) :=
    b.second.second.inst 150 (by decide)
  have k : Seq Γ (imp (succAt 150 151) (mem 150 1)) :=
    ((Seq.mp.liftTree less).mp (Seq.pair b.first Seq.top.weak.weak)).mp Seq.top.weak
  have n : Seq Γ (neg (vacuous 151)) := (Seq.mp.liftTree nonempty).mp Seq.top
  have z : Seq Γ (neg (conj (vacuous 151) (eq 152 I))) := Seq.deny Seq.top.first n.weak
  let c := conj (left 151 152) (edge 130 152 I)
  let d := conj (succAt 150 151) (edge Q 150 152)
  have impossible : Seq (c::Γ) (all 150 (neg d)) := by
    apply Seq.gen 150 _ (fresh (by decide))
    have x : Seq (d::c::Γ) d := Seq.top
    have y : Seq (d::c::Γ) c := Seq.top.weak
    exact Seq.deny (Seq.witness 152 (Seq.pair x.second y.second))
      (l.weak.weak.mp (k.weak.weak.mp x.first))
  have r : Seq Γ (neg (mapped 130 151)) := by
    let w := all 152 (neg c)
    have a : Seq (c::Γ) c := Seq.top
    have v : Seq Γ w := Seq.gen 152 (Seq.deny impossible (a.first.mp z.weak))
      (fresh (by decide))
    exact Seq.deny v.weak Seq.top
  exact Seq.gen 151 r.intro.intro (fresh (by decide))

def positiveLength := ex 113 (conj (succAt 1 113) (lengthAt (mapped 130) 113))

def fromLimit : Rule limit positiveLength := by
  have h : Seq [limit] limit := Seq.top
  have s : Seq [limit] (imp (N 1) (ex 5 (succAt 1 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 1 (by decide)
  have e : Seq [limit] (ex 113 (succAt 1 113)) := Alpha.convert (s.mp h.first) (by decide)
  have t : Seq ctx (lengthAt (mapped 130) 113) :=
    Seq.pair natural (Seq.pair positive (Seq.pair returned minimal))
  have d : Seq [limit] positiveLength :=
    Seq.obtainEx e (Seq.witness 113 (Seq.pair Seq.top t)) (fresh (by decide)) (by decide)
  exact d.intro.proof

def witness := ex 113 (conj (succAt 1 113) (image 130 113))

def derive : Rule (conj Projection.laws firstHit) witness := by
  let a := conj Projection.laws firstHit
  have h : Seq [a] a := Seq.top
  have l := (Seq.mp.liftTree transfer).mp (Seq.pair h.first.second h.second)
  have t := (Seq.mp.liftTree fromLimit).mp l
  have d : Seq [a] witness := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    let c := conj (succAt 1 113) (lengthAt (mapped 130) 113)
    have b : Seq [c,a] c := Seq.top
    exact Seq.witness 113 (Seq.pair b.first (Seq.pair h.first.first.weak b.second))
  exact d.intro.proof

#check derive
#print axioms derive
end LTF.UP1.ProjectedLength
