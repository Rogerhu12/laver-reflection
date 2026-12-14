import LTF.UD1.Prefix
import LTF.UD1.LeftValues

/-! D02. Multiplication by the generator is a step of Q, with E(0) = I.
At the endpoint E(d) = I identifies the very same product with E(0). -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Descent (edge I)
open Stage (mul elt g)
open Orbit (Q)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def turnData := conj Stage.origin (conj (mul I g g)
  (conj LeftGraph.next (conj typedLeft (conj (elt g) Distribution.inhabited))))
def turn (x : Nat) := ex 132 (conj (edge Q 120 132) (mul x g 132))

def generatorAtOne : Rule Stage.origin (imp one (left 124 g)) := by
  let Γ := [neg (left 124 g),one,Stage.origin]
  have d : Seq Γ Stage.origin := Seq.top.weak.weak
  have a : Seq Γ (all 0 (imp (vacuous 0) (neg (succAt 0 124)))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    let Δ := succAt 0 124::vacuous 0::Γ
    have o : Seq Γ (imp (vacuous 0)
        (conj (edge Q 0 g) (conj (all 15 (imp (edge Q 0 15) (eq 15 g)))
          (all 15 (imp (edge Right.P 0 15) (eq 15 g)))))) := d.inst 0 (by decide)
    have q : Seq Δ (edge Q 0 g) := (o.weak.weak.mp Seq.top.weak).first
    have s : Seq Δ (succAt 0 124) := Seq.top
    have t : Seq Δ (ex 150 (conj (succAt 150 124) (edge Q 150 g))) := by
      apply Seq.deny (Seq.pair s q).weak
      let u := all 150 (neg (conj (succAt 150 124) (edge Q 150 g)))
      exact (Seq.top : Seq (u::Δ) u).inst 0 (by decide)
    have l : Seq Δ (left 124 g) := t.weak.intro
    exact Seq.deny l Seq.top.weak.weak
  exact (Seq.raa a Seq.top.weak).intro.intro.proof

private def startTurn : Rule turnData (imp (vacuous 120) (turn I)) := by
  let Γ := [vacuous 120,turnData]
  have h : Seq Γ turnData := Seq.top.weak
  have o : Seq Γ (imp (vacuous 120)
      (conj (edge Q 120 g) (conj (all 15 (imp (edge Q 120 15) (eq 15 g)))
        (all 15 (imp (edge Right.P 120 15) (eq 15 g)))))) := h.first.inst 120 (by decide)
  have t : Seq Γ (turn I) := by
    apply Seq.deny (Seq.pair (o.mp Seq.top).first h.second.first).weak
    let u := all 132 (neg (conj (edge Q 120 132) (mul I g 132)))
    exact (Seq.top : Seq (u::Γ) u).inst g (by decide)
  exact t.intro.intro.proof

private def turnCtx := [neg (turn 130),left 120 130,turnData]
private def predecessor := conj (succAt 150 120) (edge Q 150 130)

private def beforeTurn : Seq turnCtx (ex 150 predecessor) := by
  have h : Seq turnCtx turnData := Seq.top.weak.weak
  have n : Seq turnCtx (neg (turn 130)) := Seq.top
  have l : Seq turnCtx (left 120 130) := Seq.top.weak
  have d := (Seq.mp.liftTree startTurn).mp h
  let u := conj (vacuous 120) (eq 130 I)
  have r : Seq (u::turnCtx) u := Seq.top
  exact l.mp (Seq.deny (d.weak.mp r.first) (eqMove r.second n.weak (by decide)))

def turnExists : Rule turnData (imp (left 120 130) (turn 130)) := by
  have h : Seq turnCtx turnData := Seq.top.weak.weak
  have t := h.second.second.second
  have x := t.first.spec.spec.mp (Seq.top.weak : Seq turnCtx (left 120 130))
  have y : Seq turnCtx (imp (conj (elt 130) (elt g)) (ex 48 (mul 130 g 48))) :=
    (t.second.second.inst 130 (by decide)).inst g (by decide)
  have m : Seq turnCtx (ex 132 (mul 130 g 132)) :=
    Alpha.convert (y.mp (Seq.pair x t.second.first)) (by decide)
  have l : Seq turnCtx (imp (edge Q 150 130) (all 5 (imp (succAt 150 5)
      (all 4 (iff (edge Q 5 4) (mul 130 g 4)))))) :=
    (h.second.second.first.inst 150 (by decide)).inst 130 (by decide)
  have d : Seq turnCtx (turn 130) := by
    apply Seq.obtainEx beforeTurn _ (fresh (by decide)) (by decide)
    let Γ := predecessor::turnCtx
    have p : Seq Γ predecessor := Seq.top
    have a : Seq Γ (imp (succAt 150 120) (all 4 (iff (edge Q 120 4) (mul 130 g 4)))) :=
      (l.weak.mp p.second).inst 120 (by decide)
    have b : Seq Γ (iff (edge Q 120 132) (mul 130 g 132)) :=
      (a.mp p.first).inst 132 (by decide)
    apply Seq.obtainEx m.weak _ (fresh (by decide)) (by decide)
    exact Seq.witness 132 (Seq.pair (b.second.weak.mp Seq.top) Seq.top)
  exact (Seq.raa d Seq.top).intro.intro.proof

private def rowData := conj listing (conj turnData (conj singleLeft (left 70 I)))
private def inner := [succAt 120 126,zero,one,mem 120 70,rowData]
private def pairCtx := [conj (edge Q 120 132) (mul 130 g 132),left 120 130] ++ inner
private def output := conj (imp (mem 126 70) (represents 120 124 126))
  (imp (eq 126 70) (represents 120 124 125))

private def successorEntry : Seq pairCtx (left 126 132) := by
  have h : Seq pairCtx (conj (edge Q 120 132) (mul 130 g 132)) := Seq.top
  have s : Seq pairCtx (succAt 120 126) := Seq.top.weak.weak
  have d : Seq pairCtx (ex 150 (conj (succAt 150 126) (edge Q 150 132))) := by
    apply Seq.deny (Seq.pair s h.first).weak
    let t := all 150 (neg (conj (succAt 150 126) (edge Q 150 132)))
    exact (Seq.top : Seq (t::pairCtx) t).inst 120 (by decide)
  exact d.weak.intro

private def atEndpoint : Seq pairCtx (imp (eq 126 70) (left 125 132)) := by
  have d : Seq pairCtx rowData := Seq.top.weak.weak.weak.weak.weak.weak
  have z : Seq pairCtx zero := Seq.top.weak.weak.weak
  have f : Seq pairCtx (imp (left 70 132) (imp (left 70 I) (eq 132 I))) :=
    ((d.second.second.first.inst 70 (by decide)).inst 132 (by decide)).inst I (by decide)
  let Γ := eq 126 70::pairCtx
  have e : Seq Γ (eq 126 70) := Seq.top
  have x : Seq Γ (left 70 132) := eqMove e successorEntry.weak (by decide)
  have y := (f.weak.mp x).mp d.second.second.second.weak
  have m := Seq.pair z.weak y
  exact Seq.intro (Seq.intro (Seq.boom m.weak Seq.top))

private def observe : Seq pairCtx output := by
  have d : Seq pairCtx rowData := Seq.top.weak.weak.weak.weak.weak.weak
  have h : Seq pairCtx (conj (edge Q 120 132) (mul 130 g 132)) := Seq.top
  have l : Seq pairCtx (left 120 130) := Seq.top.weak
  have o : Seq pairCtx one := Seq.top.weak.weak.weak.weak
  have y := ((Seq.mp.liftTree generatorAtOne).mp d.second.first.first).mp o
  have a : Seq pairCtx (represents 120 124 126) := by
    apply Seq.witness 130
    have t := Seq.witness 132 (Seq.pair l (Seq.pair y (Seq.pair successorEntry h.second)))
    apply Seq.deny t.weak
    let u := all 131 (neg (ex 132 (conj (left 120 130) (conj (left 124 131)
      (conj (left 126 132) (mul 130 131 132))))))
    exact (Seq.top : Seq (u::pairCtx) u).inst g (by decide)
  have b : Seq pairCtx (imp (eq 126 70) (represents 120 124 125)) := by
    apply Seq.intro
    apply Seq.witness 130
    let Γ := eq 126 70::pairCtx
    have w : Seq Γ (left 125 132) := atEndpoint.weak.mp Seq.top
    have t := Seq.witness 132 (Seq.pair l.weak (Seq.pair y.weak (Seq.pair w h.second.weak)))
    apply Seq.deny t.weak
    let u := all 131 (neg (ex 132 (conj (left 120 130) (conj (left 124 131)
      (conj (left 125 132) (mul 130 131 132))))))
    exact (Seq.top : Seq (u::Γ) u).inst g (by decide)
  exact Seq.pair a.weak.intro b

private def readStep : Rule rowData Arithmetic.next := by
  have d : Seq inner rowData := Seq.top.weak.weak.weak.weak
  have x := d.first.spec.mp (Seq.top.weak.weak.weak : Seq inner (mem 120 70))
  have y := (Seq.mp.liftTree turnExists).mp d.second.first
  have a : Seq inner output := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx (y.weak.mp Seq.top) observe (fresh (by decide)) (by decide)
  have u := Seq.gen 126 a.intro (fresh (by decide))
  have v := Seq.gen 125 u.intro (fresh (by decide))
  have w := Seq.gen 124 v.intro (fresh (by decide))
  exact (Seq.gen 120 w.intro (fresh (by decide))).intro.proof

def getTurnData : Rule sized turnData := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have b := c.first.first
  have a := b.first.second.first
  have p := b.first.second.second.second.first
  have l := b.second.first.first.second
  have t := (Seq.mp.liftTree leftTyped).mp (Seq.pair a.first.first l.first)
  have u : Seq [sized] (imp (elt g) (conj (mul I g g) (mul g I I))) :=
    a.second.second.first.inst g (by decide)
  have m := ((Seq.mp.liftTree Distribution.outputs).mp a.second.first).first
  have j : Seq [sized] turnData := Seq.pair p.first.second.second
    (Seq.pair (u.mp a.first.second).first
      (Seq.pair l.second.second (Seq.pair t (Seq.pair a.first.second m))))
  exact j.intro.proof

def increment : Rule sized Arithmetic.next := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  have b := c.first.first
  have i := b.first.second.second.second.first.second.first
  have l := b.second.first.first.second
  have j := (Seq.mp.liftTree getTurnData).mp h
  have w := (Seq.mp.liftTree listRows).mp (Seq.pair i c.second.first.first)
  have s := (Seq.mp.liftTree leftUnique).mp (Seq.pair i l.second.first)
  have r := Seq.pair w (Seq.pair j (Seq.pair s c.second.first.second.second.first))
  exact ((Seq.mp.liftTree readStep).mp r).intro.proof

#print axioms increment
end LTF.UD1
