import LTF.C.Readout.Table

/-!
The four existential outputs of LTForm.distribF use the same indices
in all five cells. The representatives of a,b,c,x are chosen once. The
same representatives of y,z,w are then tested by the last action.
-/
namespace LTF.C.Hilbert.Readout.Distrib
open Formula
open Stage (elt mul)
open Coordinates (label)
open Table (cell action inputs inRange triple)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def four := conj (cell 71 72 73) (conj (cell 70 71 74)
  (conj (cell 70 72 75) (cell 70 73 76)))
def valid := conj Stage.ld (conj Coordinates.total Table.visible)
private def test := triple 74 75 76 81 82 83
private def tailCtx := [test,four,valid]
private def ctx := label 73 46::label 72 43::label 71 42::label 70 41::tailCtx

private def types : Seq ctx (conj (elt 41) (conj (elt 42) (elt 43))) := by
  have h : Seq ctx valid := Seq.top.weak.weak.weak.weak.weak.weak
  have e := h.second.second
  have a : Seq ctx (imp (label 70 41) (conj (OrbitClosure.hit 41) (elt 41))) :=
    e.spec.inst 41 (by decide)
  have b : Seq ctx (imp (label 71 42) (conj (OrbitClosure.hit 42) (elt 42))) :=
    (e.inst 71 (by decide)).inst 42 (by decide)
  have c : Seq ctx (imp (label 72 43) (conj (OrbitClosure.hit 43) (elt 43))) :=
    (e.inst 72 (by decide)).inst 43 (by decide)
  exact Seq.pair (a.mp Seq.top.weak.weak.weak).second
    (Seq.pair (b.mp Seq.top.weak.weak).second (c.mp Seq.top.weak).second)

private def products := conj (mul 41 42 81)
  (conj (mul 41 43 82) (conj (mul 42 43 46) (mul 41 46 83)))
private def read : Seq ctx products := by
  have f : Seq ctx four := Seq.top.weak.weak.weak.weak.weak
  have t : Seq ctx test := Seq.top.weak.weak.weak.weak
  have a : Seq ctx (label 70 41) := Seq.top.weak.weak.weak
  have b : Seq ctx (label 71 42) := Seq.top.weak.weak
  have c : Seq ctx (label 72 43) := Seq.top.weak
  have x : Seq ctx (label 73 46) := Seq.top
  have u : Seq ctx (imp (triple 70 71 74 41 42 81) (mul 41 42 81)) :=
    ((f.second.first.second.second.inst 41 (by decide)).inst 42 (by decide)).inst 81 (by decide)
  have v : Seq ctx (imp (triple 70 72 75 41 43 82) (mul 41 43 82)) :=
    ((f.second.second.first.second.second.inst 41 (by decide)).inst 43 (by decide)).inst 82 (by decide)
  have q : Seq ctx (imp (triple 71 72 73 42 43 46) (mul 42 43 46)) :=
    ((f.first.second.second.inst 42 (by decide)).inst 43 (by decide)).inst 46 (by decide)
  have p : Seq ctx (imp (triple 70 73 76 41 46 83) (mul 41 46 83)) :=
    ((f.second.second.second.second.second.inst 41 (by decide)).inst 46 (by decide)).spec
  exact Seq.pair (u.mp (Seq.pair a (Seq.pair b t.first)))
    (Seq.pair (v.mp (Seq.pair a (Seq.pair c t.second.first)))
      (Seq.pair (q.mp (Seq.pair b (Seq.pair c x)))
        (p.mp (Seq.pair a (Seq.pair x t.second.second)))))

private def last : Seq ctx (mul 81 82 83) := by
  have h : Seq ctx valid := Seq.top.weak.weak.weak.weak.weak.weak
  have l := h.first.spec.spec.spec.mp types
  have s : Seq ctx (imp (conj (mul 41 42 81) (conj (mul 41 43 82) (mul 42 43 46)))
      (all 47 (imp (mul 41 46 47) (mul 81 82 47)))) :=
    ((l.inst 81 (by decide)).inst 82 (by decide)).spec
  have r := read
  have w : Seq ctx (imp (mul 41 46 83) (mul 81 82 83)) :=
    (s.mp (Seq.pair r.first (Seq.pair r.second.first r.second.second.first))).inst 83 (by decide)
  exact w.mp r.second.second.second

private def pick : Tree (imp Coordinates.total (all 70 (imp (inRange 70)
    (ex 41 (label 70 41))))) := by
  let Γ := [inRange 70,Coordinates.total]
  have a : Seq Γ Coordinates.total := Seq.top.weak
  have u : Seq Γ (imp (inRange 70) (ex 60 (label 70 60))) := a.inst 70 (by decide)
  have m : Seq Γ (ex 41 (label 70 41)) := by
    apply Seq.deny _ (u.mp Seq.top).weak
    let k := all 41 (neg (label 70 41))
    exact Seq.gen 60 ((Seq.top : Seq (k::Γ) k).inst 60 (by decide)) (fresh (by decide))
  exact (Seq.gen 70 m.intro (fresh (by decide))).intro.proof

private def choose : Seq tailCtx (mul 81 82 83) := by
  have h : Seq tailCtx valid := Seq.top.weak.weak
  have f : Seq tailCtx four := Seq.top.weak
  have w := (Seq.mp.liftTree pick).mp h.second.first
  have a := w.spec.mp f.second.first.first.first
  have b : Seq tailCtx (imp (inRange 71) (ex 41 (label 71 41))) := w.inst 71 (by decide)
  have c : Seq tailCtx (imp (inRange 72) (ex 41 (label 72 41))) := w.inst 72 (by decide)
  have x : Seq tailCtx (imp (inRange 73) (ex 41 (label 73 41))) := w.inst 73 (by decide)
  have u : Seq tailCtx (ex 42 (label 71 42)) := by
    apply Seq.deny _ (b.mp f.first.first.first).weak
    let k := all 42 (neg (label 71 42))
    exact Seq.gen 41 ((Seq.top : Seq (k::tailCtx) k).inst 41 (by decide)) (fresh (by decide))
  have v : Seq tailCtx (ex 43 (label 72 43)) := by
    apply Seq.deny _ (c.mp f.first.first.second).weak
    let k := all 43 (neg (label 72 43))
    exact Seq.gen 41 ((Seq.top : Seq (k::tailCtx) k).inst 41 (by decide)) (fresh (by decide))
  have y : Seq tailCtx (ex 46 (label 73 46)) := by
    apply Seq.deny _ (x.mp f.first.second.first).weak
    let k := all 46 (neg (label 73 46))
    exact Seq.gen 41 ((Seq.top : Seq (k::tailCtx) k).inst 41 (by decide)) (fresh (by decide))
  apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx u.weak _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx v.weak.weak _ (fresh (by decide)) (by decide)
  exact Seq.obtainEx y.weak.weak.weak last (fresh (by decide)) (by decide)

def close : Tree (imp valid (imp four (cell 74 75 76))) := by
  have f : Seq [four,valid] four := Seq.top
  have w : Seq [four,valid] (action 74 75 76) := by
    apply Seq.gen 81 _ (fresh (by decide))
    apply Seq.gen 82 _ (fresh (by decide))
    apply Seq.gen 83 _ (fresh (by decide))
    exact choose.intro
  exact (Seq.pair (Seq.pair f.second.first.second.first f.second.second.first.second.first)
    (Seq.pair f.second.second.second.second.first w)).intro.intro.proof

def five := conj (cell 71 72 73) (conj (cell 70 71 74)
  (conj (cell 70 72 75) (conj (cell 70 73 76) (cell 74 75 76))))
def outputs := ex 73 (ex 74 (ex 75 (ex 76 five)))
def domain := conj (inRange 70) (inputs 71 72)
def laws := all 70 (all 71 (all 72 (imp domain outputs)))

private def supply := all 90 (all 91 (imp (inputs 90 91) (ex 92 (cell 90 91 92))))
private def takeCell : Tree (imp Table.total supply) := by
  let Γ := [inputs 90 91,Table.total]
  have h : Seq Γ Table.total := Seq.top.weak
  have e : Seq Γ (imp (inputs 90 91) (ex 72 (conj (inRange 72) (cell 90 91 72)))) :=
    (h.inst 90 (by decide)).inst 91 (by decide)
  have z : Seq Γ (ex 92 (cell 90 91 92)) := by
    apply Seq.obtainEx (e.mp Seq.top) _ (fresh (by decide)) (by decide)
    let Δ := conj (inRange 72) (cell 90 91 72)::Γ
    have a : Seq Δ (conj (inRange 72) (cell 90 91 72)) := Seq.top
    apply Seq.deny a.second.weak
    let k := all 92 (neg (cell 90 91 92))
    exact (Seq.top : Seq (k::Δ) k).inst 72 (by decide)
  exact (Seq.gen 90 (Seq.gen 91 z.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

private def args := [domain,supply,valid]
private def full := cell 70 73 76::cell 70 72 75::cell 70 71 74::cell 71 72 73::args
private def finish : Seq full outputs := by
  have v : Seq full valid := Seq.top.weak.weak.weak.weak.weak.weak
  have x : Seq full (cell 71 72 73) := Seq.top.weak.weak.weak
  have y : Seq full (cell 70 71 74) := Seq.top.weak.weak
  have z : Seq full (cell 70 72 75) := Seq.top.weak
  have w : Seq full (cell 70 73 76) := Seq.top
  have f : Seq full four := Seq.pair x (Seq.pair y (Seq.pair z w))
  have l := ((Seq.mp.liftTree close).mp v).mp f
  have a : Seq full five := Seq.pair x (Seq.pair y (Seq.pair z (Seq.pair w l)))
  exact Seq.witness 73 (Seq.witness 74 (Seq.witness 75 (Seq.witness 76 a)))

private def chooseAll : Seq args outputs := by
  have h : Seq args supply := Seq.top.weak
  have n : Seq args domain := Seq.top
  have x₀ : Seq args (imp (inputs 71 72) (ex 92 (cell 71 72 92))) :=
    (h.inst 71 (by decide)).inst 72 (by decide)
  have x : Seq args (ex 73 (cell 71 72 73)) := by
    apply Seq.deny _ (x₀.mp n.second).weak
    let u := all 73 (neg (cell 71 72 73))
    exact Seq.gen 92 ((Seq.top : Seq (u::args) u).inst 92 (by decide)) (fresh (by decide))
  have y₀ : Seq args (imp (inputs 70 71) (ex 92 (cell 70 71 92))) :=
    (h.inst 70 (by decide)).inst 71 (by decide)
  have y : Seq args (ex 74 (cell 70 71 74)) := by
    apply Seq.deny _ (y₀.mp (Seq.pair n.first n.second.first)).weak
    let u := all 74 (neg (cell 70 71 74))
    exact Seq.gen 92 ((Seq.top : Seq (u::args) u).inst 92 (by decide)) (fresh (by decide))
  have z₀ : Seq args (imp (inputs 70 72) (ex 92 (cell 70 72 92))) :=
    (h.inst 70 (by decide)).inst 72 (by decide)
  have z : Seq args (ex 75 (cell 70 72 75)) := by
    apply Seq.deny _ (z₀.mp (Seq.pair n.first n.second.second)).weak
    let u := all 75 (neg (cell 70 72 75))
    exact Seq.gen 92 ((Seq.top : Seq (u::args) u).inst 92 (by decide)) (fresh (by decide))
  apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
  let Γ := cell 71 72 73::args
  have old : Seq Γ (cell 71 72 73) := Seq.top
  have w₀ : Seq args (imp (inputs 70 73) (ex 92 (cell 70 73 92))) :=
    (h.inst 70 (by decide)).inst 73 (by decide)
  have w : Seq Γ (ex 76 (cell 70 73 76)) := by
    apply Seq.deny _ (w₀.weak.mp (Seq.pair n.first.weak old.second.first)).weak
    let u := all 76 (neg (cell 70 73 76))
    exact Seq.gen 92 ((Seq.top : Seq (u::Γ) u).inst 92 (by decide)) (fresh (by decide))
  apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx z.weak.weak _ (fresh (by decide)) (by decide)
  exact Seq.obtainEx w.weak.weak finish (fresh (by decide)) (by decide)

def derive : Tree (imp Reduction.data (imp Reduction.positive laws)) := by
  let Γ := [Reduction.positive,Reduction.data]
  have h : Seq Γ Reduction.data := Seq.top.weak
  have p : Seq Γ Reduction.positive := Seq.top
  have s := ((Seq.mp.liftTree Table.prepare).mp h).mp p
  have l : Seq Γ valid :=
    Seq.pair h.second.first.second.second.second (Seq.pair s.first.first s.second.first)
  have t := (Seq.mp.liftTree takeCell).mp (((Seq.mp.liftTree Table.derive).mp h).mp p).first
  have a : Seq [supply,valid] laws := by
    apply Seq.gen 70 _ (fresh (by decide))
    apply Seq.gen 71 _ (fresh (by decide))
    apply Seq.gen 72 _ (fresh (by decide))
    exact chooseAll.intro
  exact (((Seq.mp.liftTree a.intro.intro.proof).mp l).mp t).intro.intro.proof

end LTF.C.Hilbert.Readout.Distrib
