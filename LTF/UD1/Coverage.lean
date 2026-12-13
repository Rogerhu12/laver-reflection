import LTF.UD1.Bounds

/-! Cover the orbit by the actual interval [0,d). Its last positive
Q-index is d-1. At I the representative is the empty ordinal, not d. -/
namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic
open Descent (edge I)
open Orbit (Q)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def representable (x : Nat) := ex 122 (conj (mem 122 70) (left 122 x))
def covers := all 60 (imp (onOrbit 60) (representable 60))
def ranges := all 120 (all 130 (imp (left 120 130) (onOrbit 130)))

private def returning := conj (succAt 1 70) (edge Q 1 I)
private def original := conj Reduction.data length

private def endpoint : Rule length (ex 1 returning) := by
  have h : Seq [length] length := Seq.top
  have n : Seq [length] (neg (vacuous 70)) := by
    have z : Seq [vacuous 70,length] (vacuous 70) := Seq.top
    have a : Seq [vacuous 70,length] (mem 70 70) := by
      apply Seq.obtainEx h.second.first.weak _ (fresh (by decide)) (by decide)
      exact Seq.boom Seq.top.second (z.weak.inst 157 (by decide))
    exact Seq.deny a (z.inst 70 (by decide))
  have e := h.second.second.first.mp (Seq.deny Seq.top.first n.weak)
  have r : Seq [length] (ex 1 returning) := Alpha.convert e (by decide)
  exact r.intro.proof

private def earlier : Rule length
    (imp (advanceBelow 1 70) (all 2 (imp (mem 2 1) (neg (Orbit.atUnit 2))))) := by
  let Γ := [Orbit.atUnit 2,mem 2 1,advanceBelow 1 70,length]
  have h : Seq Γ length := Seq.top.weak.weak.weak
  have a : Seq Γ (advanceBelow 1 70) := Seq.top.weak.weak
  have t : Seq Γ (imp (mem 2 1) (ex 121 (raised 2 121 70))) := a.inst 2 (by decide)
  have k : Seq Γ (imp (mem 121 70) (imp (pos 121) (neg (left 121 I)))) :=
    h.second.second.second.inst 121 (by decide)
  have v : Seq Γ (mem 20 20) := by
    apply Seq.obtainEx (t.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    let Δ := raised 2 121 70::Γ
    have r : Seq Δ (raised 2 121 70) := Seq.top
    have q : Seq Δ (edge Q 2 I) := Seq.top.weak
    have u : Seq Δ (ex 150 (conj (succAt 150 121) (edge Q 150 I))) := by
      apply Seq.deny (Seq.pair r.first q).weak
      let p := all 150 (neg (conj (succAt 150 121) (edge Q 150 I)))
      exact (Seq.top : Seq (p::Δ) p).inst 2 (by decide)
    exact Seq.boom u.weak.intro ((k.weak.mp r.second.second).mp r.second.first)
  have d := Seq.deny v (Seq.mp.liftTree CriticalMove.noSelf)
  exact (Seq.gen 2 d.intro (fresh (by decide))).intro.intro.proof

private def liftCover := conj (pos 70) (conj (advanceBelow 1 70) OrbitCover.cover)
private def riseCover : Rule original (imp returning liftCover) := by
  let Γ := [returning,original]
  have h : Seq Γ original := Seq.top.weak
  have e : Seq Γ returning := Seq.top
  have t : Seq Γ (imp (edge Q 1 I) (naturalAt 1)) :=
    (((Seq.mp.liftTree (Tree.generalize 13 OrbitClosure.natural)).inst 1 (by decide)).mp
      h.first.second.second.second.first.second.first).inst I (by decide)
  have s : Seq Γ (imp (naturalAt 1) (imp (succAt 1 70) (advanceBelow 1 70))) :=
    ((Seq.mp.liftTree (Tree.generalize 4 (Tree.generalize 5 stepBelow))).inst 1
      (by decide)).inst 70 (by decide)
  have n := t.mp e.second
  have b := (s.mp n).mp e.first
  have u := ((Seq.mp.liftTree earlier).mp h.second).mp b
  have r : Seq Γ Reduction.positive := Seq.pair n (Seq.pair e.second u)
  have c := ((Seq.mp.liftTree OrbitCover.derive).mp h.first).mp r
  exact (Seq.pair h.second.second.first (Seq.pair b c)).intro.intro.proof

private def residue : Rule liftCover covers := by
  let Γ := [neg (representable 60),onOrbit 60,liftCover]
  have h : Seq Γ liftCover := Seq.top.weak.weak
  have n : Seq Γ (neg (eq 60 I)) := by
    have p : Seq Γ (ex 122 (conj (vacuous 122) (mem 122 70))) :=
      Alpha.convert h.first (by decide)
    have u : Seq (eq 60 I::Γ) (representable 60) := by
      apply Seq.obtainEx p.weak _ (fresh (by decide)) (by decide)
      let Δ := conj (vacuous 122) (mem 122 70)::eq 60 I::Γ
      have z : Seq Δ (conj (vacuous 122) (mem 122 70)) := Seq.top
      have l : Seq Δ (left 122 60) :=
        Seq.intro (Seq.boom (Seq.pair z.first.weak Seq.top.weak.weak) Seq.top)
      exact Seq.witness 122 (Seq.pair z.second l)
    exact Seq.deny u Seq.top.weak
  have r := (h.second.second.spec.mp (Seq.top.weak : Seq Γ (onOrbit 60))).mp n
  have a : Seq Γ (imp (mem 16 1) (ex 121 (raised 16 121 70))) :=
    h.second.first.inst 16 (by decide)
  have d : Seq Γ (representable 60) := by
    apply Seq.obtainEx r _ (fresh (by decide)) (by decide)
    let Δ := conj (mem 16 1) (edge Q 16 60)::Γ
    have m : Seq Δ (conj (mem 16 1) (edge Q 16 60)) := Seq.top
    have y : Seq Δ (ex 122 (raised 16 122 70)) :=
      Alpha.convert (a.weak.mp m.first) (by decide)
    apply Seq.obtainEx y _ (fresh (by decide)) (by decide)
    let Θ := raised 16 122 70::Δ
    have w : Seq Θ (raised 16 122 70) := Seq.top
    have t : Seq Θ (ex 150 (conj (succAt 150 122) (edge Q 150 60))) := by
      apply Seq.deny (Seq.pair w.first m.second.weak).weak
      let p := all 150 (neg (conj (succAt 150 122) (edge Q 150 60)))
      exact (Seq.top : Seq (p::Θ) p).inst 16 (by decide)
    exact Seq.witness 122 (Seq.pair w.second.second t.weak.intro)
  exact (Seq.gen 60 (Seq.raa d Seq.top).intro (fresh (by decide))).intro.proof

def coverage : Rule sized covers := by
  have a : Seq [original] original := Seq.top
  have e := (Seq.mp.liftTree endpoint).mp a.second
  have u := (Seq.mp.liftTree riseCover).mp a
  have v : Seq [original] covers := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree residue).mp (u.weak.mp Seq.top)
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  exact ((Seq.mp.liftTree v.intro.proof).mp
    (Seq.pair c.first.first.first c.second.first)).intro.proof

private def unitHit : Rule length (onOrbit I) := by
  have h : Seq [length] (ex 1 returning) := ⟨endpoint⟩
  have r : Seq [length] (onOrbit I) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have t : Seq [returning,length] returning := Seq.top
    apply Seq.deny t.second.weak
    let p := all 13 (neg (edge Q 13 I))
    exact (Seq.top : Seq [p,returning,length] p).inst 1 (by decide)
  exact r.intro.proof

def rangeOnOrbit : Rule length ranges := by
  let Γ := [neg (onOrbit 130),left 120 130,length]
  have h : Seq Γ length := Seq.top.weak.weak
  have n : Seq Γ (neg (onOrbit 130)) := Seq.top
  have l : Seq Γ (left 120 130) := Seq.top.weak
  have b : Seq Γ (neg (conj (vacuous 120) (eq 130 I))) := by
    have e : Seq (conj (vacuous 120) (eq 130 I)::Γ) (eq 130 I) := Seq.top.second
    exact Seq.deny ((Seq.mp.liftTree unitHit).mp h).weak (eqMove e n.weak (by decide))
  have d : Seq Γ (onOrbit 130) := by
    apply Seq.obtainEx (l.mp b) _ (fresh (by decide)) (by decide)
    let Δ := conj (succAt 150 120) (edge Q 150 130)::Γ
    have e : Seq Δ (edge Q 150 130) := Seq.top.second
    apply Seq.deny e.weak
    let p := all 13 (neg (edge Q 13 130))
    exact (Seq.top : Seq (p::Δ) p).inst 150 (by decide)
  have u := Seq.gen 130 (Seq.raa d n).intro (fresh (by decide))
  exact (Seq.gen 120 u (fresh (by decide))).intro.proof

#print axioms coverage
end LTF.UD1
