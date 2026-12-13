import LTF.C.Squares

/-! The partial graph of right powers below a surviving endpoint.

The predecessor law is one-sided. No value of P is assumed to exist
until a later entry is supplied. The Hilbert trees below recover a
single-valued, nonunit entry at every earlier index. -/

namespace LTF.C.Hilbert.Readout.RightPower

open Formula
open Descent (edge I)
open Stage (elt mul g)
open Right (P L)

def live (i : Nat) := ex 13 (conj (edge P i 13) (conj (elt 13) (neg (eq 13 I))))
def earlier (i : Nat) := all 17 (imp (mem 17 i) (live 17))
def single (i x : Nat) := all 16 (imp (edge P i 16) (eq x 16))
def survives (i : Nat) := conj (neg (eq g I)) (earlier i)
def facts (i x : Nat) :=
  conj (elt x) (conj (single i x) (imp (neg (eq x I)) (survives i)))
def invariant (i : Nat) := all 15 (imp (edge P i 15) (facts i 15))
def laws := conj (conj (elt g) Stage.total)
  (conj Stage.units (conj Stage.origin (conj Stage.row Right.powers)))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def flip {x y : Nat} {Γ : List Formula} (e : Seq Γ (eq x y)) :
    Seq Γ (eq y x) := by
  apply Seq.raa (Seq.ax (.refl y))
  have n : Seq (neg (eq y x)::Γ) (neg (eq y x)) := Seq.top
  simpa [Formula.change] using eqMove e.weak n rfl

private def initial : Seq [laws] (Induction.base (invariant 0)) := by
  change Seq [laws] (all 4 (imp (vacuous 4) (invariant 4)))
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [edge P 4 15, vacuous 4, laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have z : Seq Γ (vacuous 4) := Seq.top.weak
  have start := (h.second.second.first.spec.mp z).second.second
  have e : Seq Γ (eq 15 g) := start.spec.mp Seq.top
  have rev : Seq Γ (eq g 15) := flip e
  have m : Seq Γ (elt 15) := eqMove rev h.first.first rfl
  have u : Seq Γ (single 4 15) := by
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    have f : Seq Γ (imp (edge P 4 16) (eq 16 g)) := start.inst 16 (by decide)
    have b : Seq (edge P 4 16::Γ) (eq g 16) := flip (f.weak.mp Seq.top)
    exact eqMove b e.weak rfl
  apply Seq.pair m
  apply Seq.pair u
  apply Seq.intro
  have n : Seq (neg (eq 15 I)::Γ) (neg (eq 15 I)) := Seq.top
  apply Seq.pair (show Seq (neg (eq 15 I)::Γ) (neg (eq g I)) from eqMove e.weak n rfl)
  apply Seq.gen 17 _ (fresh (by decide))
  apply Seq.intro
  have a : Seq Γ (neg (mem 17 4)) := z.inst 17 rfl
  exact Seq.boom Seq.top a.weak.weak

private def ctx := [Right.prevPower, edge P 5 15, succAt 4 5, invariant 4, laws]

private def old : Seq ctx (facts 4 13) := by
  have h : Seq ctx (invariant 4) := Seq.top.weak.weak.weak
  have d : Seq ctx (imp (edge P 4 13) (facts 4 13)) := h.inst 13 (by decide)
  exact d.mp Seq.top.first

private def read : Seq ctx (mul g 13 15) := by
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak
  have t : Seq ctx (imp (edge L 13 15) (conj (elt 13) (mul g 13 15))) :=
    (h.second.second.second.first.inst 13 (by decide)).inst 15 (by decide)
  exact (t.mp Seq.top.second).second

private def cell := conj (elt 43) (conj (mul g 13 43)
  (all 44 (imp (mul g 13 44) (eq 43 44))))
private def value := conj (elt 15) (all 16 (imp (mul g 13 16) (eq 15 16)))

private def current : Seq ctx value := by
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak
  have t : Seq ctx (imp (conj (elt g) (elt 13)) (ex 43 cell)) :=
    (h.first.second.inst g (by decide)).inst 13 (by decide)
  apply Seq.obtainEx (t.mp (Seq.pair h.first.first old.first)) _ (fresh (by decide)) (by decide)
  have c : Seq (cell::ctx) cell := Seq.top
  have f : Seq (cell::ctx) (imp (mul g 13 15) (eq 43 15)) :=
    c.second.second.inst 15 (by decide)
  have e := f.mp read.weak
  have a : Seq (cell::ctx) (elt 15) := eqMove e c.first rfl
  have u : Seq (cell::ctx) (imp (mul g 13 16) (eq 43 16)) :=
    c.second.second.inst 16 (by decide)
  apply Seq.pair a
  apply Seq.gen 16 _ (fresh (by decide))
  exact eqMove e u (by decide)

private def other := conj (edge P 4 14) (edge L 14 16)

private def renamePredecessor : Tree (imp
    (ex 13 (conj (edge P 4 13) (edge L 13 16))) (ex 14 other)) := by
  let x := ex 13 (conj (edge P 4 13) (edge L 13 16))
  have a : Seq [x] x := Seq.top
  have m : Seq [x] (ex 14 other) := by
    apply Seq.deny _ a.weak
    have u : Seq [all 14 (neg other),x] (all 14 (neg other)) := Seq.top
    exact Seq.gen 13 (u.inst 13 (by decide)) (fresh (by decide))
  exact m.intro.proof

/-- Two entries at a successor have the same predecessor value by the
induction hypothesis. They then agree by functionality of multiplication. -/
private def unique : Seq ctx (single 5 15) := by
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak
  have r := h.second.second.second
  have e : Seq ctx (imp (edge P 5 16) (ex 13 (conj (edge P 4 13) (edge L 13 16)))) :=
    (r.second.spec.spec.mp Seq.top.weak.weak).inst 16 (by decide)
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  let Γ := edge P 5 16::ctx
  have m : Seq Γ (ex 14 other) := (Seq.mp.liftTree renamePredecessor).mp (e.weak.mp Seq.top)
  apply Seq.obtainEx m _ (fresh (by decide)) (by decide)
  have w : Seq (other::Γ) other := Seq.top
  have row : Seq ctx (imp (edge L 14 16) (conj (elt 14) (mul g 14 16))) :=
    (r.first.inst 14 (by decide)).inst 16 (by decide)
  have f : Seq ctx (imp (edge P 4 14) (eq 13 14)) := old.second.first.inst 14 (by decide)
  have eqv := f.weak.weak.mp w.first
  have a : Seq (other::Γ) (imp (mul g 14 16) (eq 15 16)) :=
    eqMove eqv current.second.spec.weak.weak (by decide)
  exact a.mp (row.weak.weak.mp w.second).second

private def notUnit : Seq (neg (eq 15 I)::ctx) (neg (eq 13 I)) := by
  have h : Seq ctx laws := Seq.top.weak.weak.weak.weak
  have u : Seq ctx (imp (elt g) (conj (mul I g g) (mul g I I))) :=
    h.second.first.inst g (by decide)
  let Γ := eq 13 I::neg (eq 15 I)::ctx
  have e : Seq Γ (eq 13 I) := Seq.top
  have r : Seq Γ (eq I 13) := flip e
  have a : Seq Γ (mul g 13 13) := eqMove r (u.mp h.first.first).second.weak.weak (by decide)
  have f : Seq ctx (imp (mul g 13 13) (eq 15 13)) := current.second.inst 13 (by decide)
  have k : Seq Γ (eq 15 I) := eqMove e (f.weak.weak.mp a) rfl
  exact Seq.deny k Seq.top.weak

private def extend : Seq (neg (eq 15 I)::ctx) (survives 5) := by
  let Γ := neg (eq 15 I)::ctx
  have p := old.second.second.weak.mp notUnit
  have l : Seq Γ (live 4) := Seq.witness 13 (Seq.pair Seq.top.weak.first
    (Seq.pair old.first.weak notUnit))
  have s : Seq Γ (succAt 4 5) := Seq.top.weak.weak.weak
  have f : Seq Γ (iff (mem 17 5) (imp (neg (mem 17 4)) (eq 17 4))) :=
    s.inst 17 (by decide)
  apply Seq.pair p.first
  apply Seq.gen 17 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.raa l.weak.weak
  let Δ := neg (live 17)::mem 17 5::Γ
  have n : Seq Δ (neg (live 17)) := Seq.top
  have outside : Seq Δ (neg (mem 17 4)) :=
    Seq.deny (p.second.spec.weak.weak.weak.mp Seq.top) n.weak
  have same := (f.first.weak.weak.mp (Seq.top.weak : Seq Δ (mem 17 5))).mp outside
  exact eqMove same n (by decide)

private def advance : Seq [laws] (Induction.step (invariant 0)) := by
  change Seq [laws] (all 4 (imp (invariant 4) (all 5 (imp (succAt 4 5) (invariant 5)))))
  have d : Seq [laws] laws := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  have next := d.second.second.second.second.spec.spec
  have h : Seq [edge P 5 15,succAt 4 5,invariant 4,laws] (ex 13 Right.prevPower) :=
    (next.weak.weak.mp Seq.top).spec.weak.mp Seq.top
  exact Seq.obtainEx h (Seq.pair current.first (Seq.pair unique extend.intro))
    (fresh (by decide)) (by decide)

def result := Induction.result (invariant 0)

def derive : Tree (imp laws result) := by
  have p := Induction.proof (invariant 0)
    ⟨by decide,by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree p).mp initial).mp advance).intro.proof

def fromData : Tree (imp Reduction.data result) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have a := h.second.first
  have b := h.second.second.second.first
  have r := b.first.second
  have l : Seq [Reduction.data] laws := Seq.pair (Seq.pair a.first.second a.second.first)
    (Seq.pair a.second.second.first (Seq.pair r.second (Seq.pair r.first b.second.second.second)))
  exact ((Seq.mp.liftTree derive).mp l).intro.proof

def through := conj (live 0) (survives 0)

def prefixProof : Tree (imp Reduction.data through) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have k := ((Seq.mp.liftTree fromData).mp h).spec.mp h.first
  have last : Seq [Reduction.data] Stage.nonzero := h.second.second.second.second.second
  have d : Seq [Reduction.data] through := by
    apply Seq.obtainEx last _ (fresh (by decide)) (by decide)
    let Γ := [conj (edge P 0 15) (neg (eq 15 I)),Reduction.data]
    have y : Seq Γ (conj (edge P 0 15) (neg (eq 15 I))) := Seq.top
    have t := k.spec.weak.mp y.first
    apply Seq.pair _ (t.second.second.mp y.second)
    apply Seq.deny (Seq.pair y.first (Seq.pair t.first y.second)).weak
    have n : Seq (all 13 (neg (conj (edge P 0 13) (conj (elt 13) (neg (eq 13 I)))))::Γ)
        (all 13 (neg (conj (edge P 0 13) (conj (elt 13) (neg (eq 13 I)))))) := Seq.top
    exact n.inst 15 (by decide)
  exact d.intro.proof

def generator : Tree (imp Reduction.data (neg (eq g I))) := by
  have d : Seq [Reduction.data] through := (Seq.mp.liftTree prefixProof).mp Seq.top
  exact d.second.first.intro.proof

def adjacent (x y : Nat) := conj (mul g x y) (mul x x y)
def transition := all 4 (imp (Statement.inductiveAtZero.change 0 4)
  (all 5 (imp (succAt 4 5) (all 13 (all 16 (imp (edge P 4 13)
    (imp (edge P 5 16) (adjacent 13 16))))))))

private def edgeCtx := [edge P 5 16,edge P 4 13,succAt 4 5,
  Statement.inductiveAtZero.change 0 4,Reduction.data]

private def nextValue : Seq edgeCtx (adjacent 13 16) := by
  have d : Seq edgeCtx Reduction.data := Seq.top.weak.weak.weak.weak
  have n : Seq edgeCtx (Statement.inductiveAtZero.change 0 4) := Seq.top.weak.weak.weak
  have p : Seq edgeCtx (edge P 4 13) := Seq.top.weak
  have u : Seq edgeCtx (imp (Statement.inductiveAtZero.change 0 4) (invariant 4)) :=
    ((Seq.mp.liftTree fromData).mp d).inst 4 (by decide)
  have t : Seq edgeCtx (imp (edge P 4 13) (facts 4 13)) :=
    (u.mp n).inst 13 (by decide)
  have m : Seq edgeCtx (imp (edge P 4 14) (eq 13 14)) :=
    (t.mp p).second.first.inst 14 (by decide)
  have sq : Seq edgeCtx (imp (Statement.inductiveAtZero.change 0 4) (Squares.test 4)) :=
    ((Seq.mp.liftTree Squares.fromAlgebra).mp d).inst 4 (by decide)
  have x : Seq edgeCtx (imp (edge P 4 13) (all 16 (Squares.law 13 16))) :=
    (sq.mp n).inst 13 (by decide)
  have a := d.second.second.second.first
  have r : Seq edgeCtx (imp (edge P 5 16) (ex 13 (conj (edge P 4 13) (edge L 13 16)))) :=
    (a.second.second.second.spec.spec.mp Seq.top.weak.weak).inst 16 (by decide)
  have row : Seq edgeCtx (imp (edge L 14 16) (conj (elt 14) (mul g 14 16))) :=
    (a.first.second.first.inst 14 (by decide)).inst 16 (by decide)
  apply Seq.obtainEx ((Seq.mp.liftTree renamePredecessor).mp (r.mp Seq.top)) _
    (fresh (by decide)) (by decide)
  have v : Seq (other::edgeCtx) other := Seq.top
  have y : Seq (other::edgeCtx) (mul g 13 16) :=
    eqMove (flip (m.weak.mp v.first)) (row.weak.mp v.second).second (by decide)
  exact Seq.pair y ((x.mp p).spec.weak.mp y)

/-- At successive entries the second value can be read both as the left
translation by g and as the square of the actual first value. -/
def squareStep : Tree (imp Reduction.data transition) := by
  have d : Seq [Reduction.data] transition := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 13 _ (fresh (by decide))
    apply Seq.gen 16 _ (fresh (by decide))
    exact nextValue.intro.intro
  exact d.intro.proof

end LTF.C.Hilbert.Readout.RightPower
