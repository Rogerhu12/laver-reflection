import LTF.UP1.ZeroLeft

/-! Synchronization before the first common column.
The invariant constructs the translated addition graph at each prefix,
keeping its output below the *same* least unit index throughout. -/

namespace LTF.UP1.Traversal
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open LTF.UP1.Append (natural)
open Orbit (Q)
open Descent (edge I)
open Stage (mul g)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def input := conj Reduction.data (conj (conj First.ticket Half.output) (succAt 1 113))
def agree (i a : Nat) := all 69 (iff (edge Q a 69) (Half.value i 69))
def position (i a : Nat) := conj (natural a) (conj (Add.iteration 113 i a)
  (conj (le a 14) (agree i a)))
def invariant (i : Nat) := imp (le i 1) (ex 180 (position i 180))

def offset : Rule input (natural 113) := by
  have h : Seq [input] input := Seq.top
  have p : Seq [input] (imp (natural 1) (all 5 (imp (succAt 1 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 1 (by decide)
  have q : Seq [input] (imp (succAt 1 113) (natural 113)) :=
    (p.mp h.second.first.first.second.second.first).inst 113 (by decide)
  exact (q.mp h.second.second).intro.proof

private def firstBound : Rule input (le 113 14) := by
  have h : Seq [input] input := Seq.top
  have t := h.second.first.first
  have a : Seq [input] (imp (natural 14) (OrbitCover.interval 14)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 14 (by decide)
  have b : Seq [input] (imp (mem 1 14) (imp (succAt 1 113) (le 113 14))) :=
    (((a.mp t.first.first).second).inst 1 (by decide)).inst 113 (by decide)
  exact ((b.mp t.second.first.first.first).mp h.second.second).intro.proof

private def zero := [vacuous 4,input]

private def origin : Seq zero (agree 4 113) := by
  have h : Seq zero input := Seq.top.weak
  have v := h.second.first.second
  have l := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.second.second
  have a : Seq zero (imp (edge Q 1 65) (all 5 (imp (succAt 1 5)
      (all 4 (iff (edge Q 5 4) (mul 65 g 4)))))) :=
    (l.inst 1 (by decide)).inst 65 (by decide)
  have b : Seq zero (imp (succAt 1 113) (all 4 (iff (edge Q 113 4) (mul 65 g 4)))) :=
    (a.mp v.first.first).inst 113 (by decide)
  have x : Seq zero (iff (edge Q 113 69) (mul 65 g 69)) :=
    (b.mp h.second.second).inst 69 (by decide)
  have y : Seq zero (iff (Half.value 4 69) (mul 65 g 69)) :=
    (v.second.first.spec.mp Seq.top).inst 69 (by decide)
  have u : Seq (edge Q 113 69::zero) (Half.value 4 69) :=
    y.second.weak.mp (x.first.weak.mp Seq.top)
  have w : Seq (Half.value 4 69::zero) (edge Q 113 69) :=
    x.second.weak.mp (y.first.weak.mp Seq.top)
  exact Seq.gen 69 (Seq.pair u.intro w.intro) (fresh (by decide))

private def start : Rule input (Induction.base (invariant 0)) := by
  have h : Seq zero input := Seq.top.weak
  have n := (Seq.mp.liftTree offset).mp h
  have p : Seq zero (imp (conj (vacuous 4) (conj (natural 113) (eq 113 113)))
      (Add.iteration 113 4 113)) :=
    ((Seq.mp.liftTree (Tree.generalize 152 (Tree.generalize 180 Add.initial))).inst 113
      (by decide)).inst 113 (by decide)
  have a := p.mp (Seq.pair Seq.top (Seq.pair n (Seq.ax (.refl 113))))
  have w : Seq zero (position 4 113) :=
    Seq.pair n (Seq.pair a (Seq.pair ((Seq.mp.liftTree firstBound).mp h) origin))
  have z : Seq zero (ex 180 (position 4 180)) := by
    let t := all 180 (neg (position 4 180))
    apply Seq.deny w.weak
    exact (Seq.top : Seq (t::zero) t).inst 113 (by decide)
  have b : Seq [input] (Induction.base (invariant 0)) := by
    change Seq [input] (all 4 (imp (vacuous 4) (invariant 4)))
    apply Seq.gen 4 _ (fresh (by decide))
    exact z.weak.intro.intro
  exact b.intro.proof

private def ctx := [le 5 1,succAt 4 5,invariant 4,natural 4,input]

private def prior : Rule (natural 120) (imp (succAt 4 5) (imp (le 5 120) (mem 4 120))) := by
  let Γ := [le 5 120,succAt 4 5,natural 120]
  have h : Seq Γ (natural 120) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top.weak
  have x : Seq Γ (le 5 120) := Seq.top
  have a : Seq Γ (iff (mem 4 5) (le 4 4)) := s.inst 4 (by decide)
  have u := a.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have b : Seq Γ (imp (natural 120) (transitive 120)) :=
    (Seq.mp.liftTree transitiveNatural).inst 120 (by decide)
  have t : Seq Γ (imp (mem 5 120) (all 2 (imp (mem 2 5) (mem 2 120)))) :=
    (b.mp h).inst 5 (by decide)
  have r : Seq (mem 5 120::Γ) (imp (mem 4 5) (mem 4 120)) :=
    (t.weak.mp Seq.top).inst 4 (by decide)
  have d : Seq (neg (mem 4 120)::Γ) (neg (mem 5 120)) :=
    Seq.deny ((r.mp u.weak).intro.weak.weak.mp Seq.top) Seq.top.weak
  have w : Seq (neg (mem 4 120)::Γ) (mem 4 120) := eqMove (x.weak.mp d) u.weak rfl
  exact (Seq.raa w Seq.top).intro.intro.intro.proof

private def before : Seq ctx (mem 4 1) := by
  have h : Seq ctx input := Seq.top.weak.weak.weak.weak
  have p : Seq ctx (imp (natural 1) (imp (succAt 4 5) (imp (le 5 1) (mem 4 1)))) :=
    (Seq.mp.liftTree (Tree.generalize 120 prior)).inst 1 (by decide)
  exact ((p.mp h.second.first.first.second.second.first).mp Seq.top.weak).mp Seq.top

private def old := position 4 180::ctx

/-- A premature terminal position contradicts the first hit on the
second traversal. This is the strict bound needed to take a step. -/
private def strict : Seq old (mem 180 14) := by
  have h : Seq old input := Seq.top.weak.weak.weak.weak.weak
  have x : Seq old (position 4 180) := Seq.top
  have a : Seq old (iff (edge Q 180 I) (Half.value 4 I)) :=
    x.second.second.second.inst I (by decide)
  have b : Seq old (imp (mem 4 1) (neg (Half.value 4 I))) :=
    h.second.first.second.second.second.second.second.inst 4 (by decide)
  have n : Seq old (neg (edge Q 180 I)) :=
    Seq.deny (a.first.weak.mp Seq.top) (b.mp before.weak).weak
  have k : Seq (neg (mem 180 14)::old) (neg (edge Q 14 I)) :=
    eqMove (x.second.second.first.weak.mp Seq.top) n.weak (by decide)
  exact Seq.raa h.second.first.first.first.second.first.weak k

private def moved := succAt 180 181::old

private def bound : Seq moved (le 181 14) := by
  have h : Seq moved input := Seq.top.weak.weak.weak.weak.weak.weak
  have a : Seq moved (imp (natural 14) (OrbitCover.interval 14)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 14 (by decide)
  have b : Seq moved (imp (mem 180 14) (imp (succAt 180 181) (le 181 14))) :=
    ((a.mp h.second.first.first.first.first).second.inst 180 (by decide)).inst 181 (by decide)
  exact (b.mp strict.weak).mp Seq.top

private def atOld := edge Q 180 68::moved

private def successor : Seq atOld (agree 5 181) := by
  have h : Seq atOld input := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have s : Seq atOld (succAt 4 5) := Seq.top.weak.weak.weak.weak
  have x : Seq atOld (position 4 180) := Seq.top.weak.weak
  have e : Seq atOld (edge Q 180 68) := Seq.top
  have v : Seq atOld (iff (edge Q 180 68) (Half.value 4 68)) :=
    x.second.second.second.inst 68 (by decide)
  have y := h.second.first.second.second.second.first
  have r := ((y.spec.mp before.weak.weak.weak).spec.mp s).spec.mp (v.first.mp e)
  have l := ((Seq.mp.liftTree LeftGraph.derive).mp h.first).second.second.second
  have a : Seq atOld (imp (edge Q 180 68) (all 5 (imp (succAt 180 5)
      (all 4 (iff (edge Q 5 4) (mul 68 g 4)))))) :=
    (l.inst 180 (by decide)).inst 68 (by decide)
  have b : Seq atOld (imp (succAt 180 181)
      (all 4 (iff (edge Q 181 4) (mul 68 g 4)))) :=
    (a.mp e).inst 181 (by decide)
  have t : Seq atOld (iff (edge Q 181 69) (mul 68 g 69)) :=
    (b.mp Seq.top.weak).inst 69 (by decide)
  have j : Seq atOld (iff (Half.value 5 69) (mul 68 g 69)) := r.spec
  have u : Seq (edge Q 181 69::atOld) (Half.value 5 69) :=
    j.second.weak.mp (t.first.weak.mp Seq.top)
  have w : Seq (Half.value 5 69::atOld) (edge Q 181 69) :=
    t.second.weak.mp (j.first.weak.mp Seq.top)
  exact Seq.gen 69 (Seq.pair u.intro w.intro) (fresh (by decide))

private def advance : Seq moved (position 5 181) := by
  have h : Seq moved input := Seq.top.weak.weak.weak.weak.weak.weak
  have x : Seq moved (position 4 180) := Seq.top.weak
  have s : Seq moved (succAt 4 5) := Seq.top.weak.weak.weak
  have n : Seq moved (natural 4) := Seq.top.weak.weak.weak.weak.weak
  have a : Seq moved (imp (natural 180) (all 5 (imp (succAt 180 5) (natural 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 180 (by decide)
  have b : Seq moved (imp (succAt 180 181) (natural 181)) :=
    (a.mp x.first).inst 181 (by decide)
  have r := b.mp (Seq.top : Seq moved (succAt 180 181))
  have f : Seq moved (imp (conj (natural 4) (conj (succAt 4 5)
      (conj (natural 181) (conj (succAt 180 181) (Add.iteration 113 4 180)))))
      (Add.iteration 113 5 181)) :=
    (Seq.mp.liftTree (Tree.generalize 152 Add.advance)).inst 113 (by decide)
  have w := f.mp (Seq.pair n (Seq.pair s (Seq.pair r (Seq.pair Seq.top x.second.first))))
  have i : Seq moved (iff (natural 180) (ex 3 (edge Q 180 3))) :=
    h.first.second.second.second.first.second.first.inst 180 (by decide)
  have u : Seq moved (ex 68 (edge Q 180 68)) := Alpha.convert (i.first.mp x.first) (by decide)
  have j := Seq.obtainEx u successor (fresh (by decide)) (by decide)
  exact Seq.pair r (Seq.pair w (Seq.pair bound j))

private def advanceEx : Seq old (ex 180 (position 5 180)) := by
  have x : Seq old (position 4 180) := Seq.top
  have p : Seq old (imp (natural 180) (ex 5 (succAt 180 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 180 (by decide)
  have q : Seq old (ex 181 (succAt 180 181)) := Alpha.convert (p.mp x.first) (by decide)
  have w : Seq moved (ex 180 (position 5 180)) := by
    let t := all 180 (neg (position 5 180))
    apply Seq.deny advance.weak
    exact (Seq.top : Seq (t::moved) t).inst 181 (by decide)
  exact Seq.obtainEx q w (fresh (by decide)) (by decide)

private def step : Rule input (Induction.onNaturals (invariant 0)) := by
  have u : Seq ctx (invariant 4) := Seq.top.weak.weak
  have p := u.mp (Seq.intro (Seq.boom before.weak Seq.top))
  have w := Seq.obtainEx p advanceEx (fresh (by decide)) (by decide)
  have s : Seq [input] (Induction.onNaturals (invariant 0)) := by
    change Seq [input] (all 4 (imp (natural 4) (imp (invariant 4)
      (all 5 (imp (succAt 4 5) (invariant 5))))))
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.intro
    exact Seq.gen 5 w.intro.intro (fresh (by decide))
  exact s.intro.proof

def reach : Rule input (ex 180 (position 1 180)) := by
  have h : Seq [input] input := Seq.top
  have b := (Seq.mp.liftTree start).mp h
  have k := (Seq.mp.liftTree step).mp h
  have i := Induction.guardedProof (invariant 0) ⟨by decide,by decide,by decide,by decide⟩
  have a : Seq [input] (imp (natural 1) (invariant 1)) :=
    (((Seq.mp.liftTree i).mp b).mp k).inst 1 (by decide)
  exact ((a.mp h.second.first.first.second.second.first).mp
    (Seq.intro (Seq.ax (.refl 1)))).intro.proof

end LTF.UP1.Traversal
