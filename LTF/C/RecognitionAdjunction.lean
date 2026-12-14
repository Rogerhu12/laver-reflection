import LTF.C.RecognitionCases

/-! Two set constructions for the old-trace test.
Both rules are ordinary ZF trees, with no assumptions on a model. -/
namespace LTF.C.Hilbert.C2.Recognition.Junk
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Restriction (unordered)

theorem clearSlots {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def over (a b : Nat) := all 67 (all 66
  (imp (mem 66 a) (imp (mem 67 66) (mem 67 b))))
private def unionAt (a b : Nat) := all 67
  (iff (mem 67 b) (ex 66 (conj (mem 66 a) (mem 67 66))))

def bound : Tree (all 60 (ex 65 (over 60 65))) := by
  have e : Seq [] (ex 65 (unionAt 60 65)) :=
    Alpha.convert ((Seq.ax .union).inst 60 (by decide)) (by decide)
  have h : Seq [unionAt 60 65] (unionAt 60 65) := Seq.top
  have d : Seq [unionAt 60 65] (over 60 65) := by
    apply Seq.gen 67 _ (clearSlots (by decide))
    apply Seq.gen 66 _ (clearSlots (by decide))
    apply Seq.intro
    apply Seq.intro
    exact h.spec.second.weak.weak.mp (Seq.witness 66 (Seq.pair Seq.top.weak Seq.top))
  exact Tree.generalize 60 ((Stage.liftEx 65 d.intro.proof).mp e.proof)

def add (a b z : Nat) := conj (mem b z) (all 67
  (conj (imp (mem 67 a) (mem 67 z))
    (imp (mem 67 z) (imp (neg (mem 67 a)) (eq 67 b)))))
private def s := unordered 62 61 61 63
private def t := unordered 64 60 62 63
private def u := unionAt 64 65
private def ctx := [u,t,s]

private def l : Seq ctx (mem 60 64) := by
  have h : Seq ctx t := Seq.top.weak
  have d : Seq ctx (iff (mem 60 64) (imp (neg (eq 60 60)) (eq 60 62))) :=
    h.inst 60 (by decide)
  exact d.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 60)) Seq.top))

private def r : Seq ctx (mem 61 65) := by
  have h : Seq ctx t := Seq.top.weak
  have k : Seq ctx s := Seq.top.weak.weak
  have d : Seq ctx (iff (mem 62 64) (imp (neg (eq 62 60)) (eq 62 62))) :=
    h.inst 62 (by decide)
  have e : Seq ctx (iff (mem 61 62) (imp (neg (eq 61 61)) (eq 61 61))) :=
    k.inst 61 (by decide)
  have p := Seq.pair (d.second.mp (Seq.intro (Seq.ax (.refl 62))))
    (e.second.mp (Seq.intro (Seq.ax (.refl 61))))
  have w : Seq ctx u := Seq.top
  have z : Seq ctx (iff (mem 61 65) (ex 66 (conj (mem 66 64) (mem 61 66)))) :=
    w.inst 61 (by decide)
  exact z.second.mp (Alpha.convert (Seq.witness 62 p) (by decide))

private def backwards : Seq ctx (imp (mem 67 65) (imp (neg (mem 67 60)) (eq 67 61))) := by
  have h : Seq ctx u := Seq.top
  have m : Seq ctx t := Seq.top.weak
  have c : Seq ctx s := Seq.top.weak.weak
  have y : Seq ctx (iff (mem 66 64) (imp (neg (eq 66 60)) (eq 66 62))) :=
    m.inst 66 (by decide)
  have v : Seq ctx (iff (mem 67 62) (imp (neg (eq 67 61)) (eq 67 61))) :=
    c.inst 67 (by decide)
  apply Seq.intro
  apply Seq.intro
  let Γ := neg (mem 67 60)::mem 67 65::ctx
  have w : Seq Γ (ex 66 (conj (mem 66 64) (mem 67 66))) := h.spec.first.weak.weak.mp Seq.top.weak
  apply Seq.obtainEx w _ (clearSlots (by decide)) (by decide)
  let Δ := conj (mem 66 64) (mem 67 66)::Γ
  have e : Seq Δ (conj (mem 66 64) (mem 67 66)) := Seq.top
  have n : Seq Δ (neg (eq 66 60)) := by
    have v0 : Seq Δ (neg (mem 67 60)) := Seq.top.weak
    have v1 : Seq (eq 66 60::Δ) (eq 66 60) := Seq.top
    exact Seq.deny (eqMove v1 e.second.weak rfl) v0.weak
  have a := (y.first.weak.weak.weak.mp e.first).mp n
  have b : Seq Δ (mem 67 62) := eqMove a e.second rfl
  have i := v.first.weak.weak.weak.mp b
  exact Seq.raa (i.weak.mp Seq.top) Seq.top

private def addAt : Seq ctx (add 60 61 65) := by
  have h : Seq ctx u := Seq.top
  have a : Seq ctx (imp (mem 67 60) (mem 67 65)) := by
    apply Seq.intro
    apply h.spec.second.weak.mp
    have v : Seq (mem 67 60::ctx) (ex 60 (conj (mem 60 64) (mem 67 60))) :=
      Seq.witness 60 (Seq.pair l.weak Seq.top)
    exact Alpha.convert v (by decide)
  exact Seq.pair r (Seq.gen 67 (Seq.pair a backwards) (clearSlots (by decide)))

def adjoin : Tree (all 60 (all 61 (ex 65 (add 60 61 65)))) := by
  have e : Seq [] (ex 62 s) :=
    Alpha.convert (((Seq.ax .pair).inst 61 (by decide)).inst 61 (by decide)) (by decide)
  have f : Seq [] (ex 64 t) :=
    Alpha.convert (((Seq.ax .pair).inst 60 (by decide)).inst 62 (by decide)) (by decide)
  have k : Seq [] (ex 65 u) := Alpha.convert ((Seq.ax .union).inst 64 (by decide)) (by decide)
  have d : Seq [] (ex 65 (add 60 61 65)) := by
    apply Seq.obtainEx e _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx f.weak _ (clearSlots (by decide)) (by decide)
    apply Seq.obtainEx k.weak.weak _ (clearSlots (by decide)) (by decide)
    exact Seq.witness 65 addAt
  exact Tree.generalize 60 (Tree.generalize 61 d.proof)

end LTF.C.Hilbert.C2.Recognition.Junk
