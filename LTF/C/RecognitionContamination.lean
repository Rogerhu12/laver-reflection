import LTF.C.RecognitionAdjunction

/-! Adding one non-pair preserves every visible cell. -/
namespace LTF.C.Hilbert.C2.Recognition.Junk
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Restriction (unordered)
open Height (pairAt cell D F describes memberOfValue inSquare)

def marker := conj (vacuous 73) (mem 73 20)
private def inner := conj (unordered 9 15 16 11) (unordered 20 8 9 12)
private def outer := conj (singleton 8 15 10) (ex 9 inner)

/-- A Kuratowski pair cannot have the empty set as a member. -/
def notPair : Rule marker (neg (pairAt 20)) := by
  have h : Seq [marker] marker := Seq.top
  have n : Seq [marker] (neg (mem 15 73)) := h.first.inst 15 (by decide)
  have v : Seq [pairAt 20,marker] (mem 15 73) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    have p : Seq [outer,pairAt 20,marker] outer := Seq.top
    apply Seq.obtainEx p.second _ (clearSlots (by decide)) (by decide)
    let Γ := [inner,outer,pairAt 20,marker]
    have a : Seq Γ inner := Seq.top
    have b : Seq Γ (iff (mem 15 8) (eq 15 15)) := (p.first.inst 15 (by decide)).weak
    have c : Seq Γ (iff (mem 15 9) (imp (neg (eq 15 15)) (eq 15 16))) :=
      a.first.inst 15 (by decide)
    have d : Seq Γ (iff (mem 73 20) (imp (neg (eq 73 8)) (eq 73 9))) :=
      a.second.inst 73 (by decide)
    have m := b.second.mp (Seq.ax (.refl 15))
    have t := c.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 15)) Seq.top))
    have x : Seq Γ (neg (eq 73 8)) := by
      have w : Seq (eq 73 8::Γ) (eq 73 8) := Seq.top
      exact Seq.deny m.weak (eqMove w n.weak.weak.weak.weak rfl)
    have y := (d.first.mp h.second.weak.weak.weak).mp x
    have z : Seq (neg (mem 15 73)::Γ) (neg (mem 15 73)) := Seq.top
    exact Seq.raa t.weak (eqMove y.weak z rfl)
  exact (Seq.deny v n.weak).intro.proof

def enlarged := conj marker (add 3 20 74)
private def cellRule : Rule enlarged (iff (cell 74) (cell 3)) := by
  have h : Seq [enlarged] enlarged := Seq.top
  have n := (Seq.mp.liftTree notPair).mp h.first
  have u : Seq [enlarged] (conj (imp (mem 7 3) (mem 7 74))
      (imp (mem 7 74) (imp (neg (mem 7 3)) (eq 7 20)))) :=
    h.second.second.inst 7 (by decide)
  have v : Seq [enlarged] (iff (cell 74) (cell 3)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
      let Γ := [conj (mem 7 74) (pairAt 7),cell 74,enlarged]
      have t : Seq Γ (conj (mem 7 74) (pairAt 7)) := Seq.top
      have a : Seq Γ (mem 7 3) := by
        have z : Seq (neg (mem 7 3)::Γ) (neg (mem 7 3)) := Seq.top
        have e := (u.second.weak.weak.mp t.first).weak.mp z
        have b : Seq (neg (mem 7 3)::Γ) (pairAt 20) := eqMove e t.second.weak (by decide)
        exact Seq.raa b n.weak.weak.weak
      exact Seq.witness 7 (Seq.pair a t.second)
    · apply Seq.intro
      apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
      let Γ := [conj (mem 7 3) (pairAt 7),cell 3,enlarged]
      have t : Seq Γ (conj (mem 7 3) (pairAt 7)) := Seq.top
      exact Seq.witness 7 (Seq.pair (u.first.weak.weak.mp t.first) t.second)
  exact v.intro.proof

def unchanged : Rule enlarged (imp (Guard.old 3) (Guard.old 74)) := by
  let Γ := [Guard.old 3,enlarged]
  have o : Seq Γ (Guard.old 3) := Seq.top
  have a : Seq Γ (describes D 74 F) := by
    apply Seq.gen 15 _ (clearSlots (by decide))
    apply Seq.gen 16 _ (clearSlots (by decide))
    apply Seq.intro
    have u : Seq (inSquare D::Γ) (iff (cell 3) (memberOfValue F)) :=
      o.second.spec.spec.weak.mp Seq.top
    have v : Seq (inSquare D::Γ) (iff (cell 74) (cell 3)) :=
      (Seq.mp.liftTree cellRule).mp Seq.top.weak.weak
    exact Seq.pair (Seq.intro (u.first.weak.mp (v.first.weak.mp Seq.top)))
      (Seq.intro (v.second.weak.mp (u.second.weak.mp Seq.top)))
  exact (Seq.pair o.first a).intro.intro.proof

end LTF.C.Hilbert.C2.Recognition.Junk
