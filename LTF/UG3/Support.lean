import LTF.UG3.Square

/-! A clean cut is supported on its stated square. This formulation
involves only three nested membership tests and no ordered-pair syntax. -/
namespace LTF.UG3.Big
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D pairAt inSquare cell)
open Restriction (unordered)
open Descent (edge)

theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def supported (w v : Nat) := all 71 (imp (mem 71 w)
  (all 72 (imp (mem 72 71) (mem 72 v))))
def support (s v : Nat) := all 70 (imp (mem 70 s) (supported 70 v))

private def inner (w : Nat) := conj (unordered 9 15 16 11) (unordered w 8 9 12)
private def outer (w : Nat) := conj (singleton 8 15 10) (ex 9 (inner w))

private def inDouble : Rule (inSquare 117)
    (imp (unordered 9 15 16 11) (imp (mem 72 9) (mem 72 117))) := by
  let Γ := [mem 72 9,unordered 9 15 16 11,inSquare 117]
  have h : Seq Γ (inSquare 117) := Seq.top.weak.weak
  have a : Seq Γ (unordered 9 15 16 11) := Seq.top.weak
  have r : Seq Γ (iff (mem 72 9) (imp (neg (eq 72 15)) (eq 72 16))) :=
    a.inst 72 (by decide)
  have v : Seq Γ (mem 72 117) := by
    apply Seq.raa h.second.weak
    have n : Seq (neg (mem 72 117)::Γ) (neg (eq 72 15)) := by
      apply Seq.deny h.first.weak.weak
      exact eqMove (Seq.top (p := eq 72 15)) (Seq.top (p := neg (mem 72 117))).weak rfl
    exact eqMove ((r.first.mp Seq.top).weak.mp n) (Seq.top (p := neg (mem 72 117))) rfl
  exact v.intro.intro.intro.proof

private def coordinates : Rule (inSquare 117) (imp (pairAt 70) (supported 70 117)) := by
  let Γ := [pairAt 70,inSquare 117]
  have h : Seq Γ (inSquare 117) := Seq.top.weak
  have u : Seq Γ (pairAt 70) := Seq.top
  have z : Seq Γ (supported 70 117) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have s : Seq (outer 70::Γ) (outer 70) := Seq.top
    apply Seq.obtainEx s.second _ (fresh (by decide)) (by decide)
    let Δ := inner 70::outer 70::Γ
    have b : Seq Δ (inner 70) := Seq.top
    have c : Seq Δ (iff (mem 71 70) (imp (neg (eq 71 8)) (eq 71 9))) :=
      b.second.inst 71 (by decide)
    have d : Seq Δ (iff (mem 72 8) (eq 72 15)) := s.first.weak.inst 72 (by decide)
    have v := ((Seq.mp.liftTree inDouble).mp h.weak.weak).mp b.first
    apply Seq.gen 71 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 72 _ (fresh (by decide))
    apply Seq.intro
    let Ξ := neg (mem 72 117)::mem 72 71::mem 71 70::Δ
    have y : Seq Ξ (mem 72 71) := Seq.top.weak
    have q : Seq Ξ (neg (mem 72 117)) := Seq.top
    have n : Seq Ξ (neg (eq 71 8)) := by
      apply Seq.deny h.first.weak.weak.weak.weak.weak.weak
      have m : Seq (eq 71 8::Ξ) (mem 72 8) :=
        eqMove (Seq.top (p := eq 71 8)) y.weak rfl
      exact eqMove (d.first.weak.weak.weak.weak.mp m) q.weak rfl
    have e : Seq Ξ (eq 71 9) := (c.first.weak.weak.weak.mp Seq.top.weak.weak).mp n
    exact Seq.raa (v.weak.weak.weak.mp (eqMove e y rfl)) q
  exact z.intro.intro.proof

def supportPiece : Rule (piece 115 117 118) (support 118 117) := by
  let p := piece 115 117 118
  let Γ := [mem 70 118,p]
  have h : Seq Γ p := Seq.top.weak
  have k : Seq Γ (imp (mem 70 118) (Height.keep 70)) := h.first.inst 70 (by decide)
  have v : Seq Γ (supported 70 117) := by
    apply Seq.obtainEx (k.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let m := conj (inSquare D) (pairAt 70)
    let Δ := m::ex 16 m::Γ
    have g : Seq Δ m := Seq.top
    have c : Seq Δ (cell 118) := by
      have a : Seq Δ (mem 70 118) := Seq.top.weak.weak
      apply Seq.deny (Seq.pair a g.second).weak
      exact (Seq.top (p := all 7 (neg (conj (mem 7 118) (pairAt 7))))).inst 70 (by decide)
    have u := ((h.second.spec.spec.weak.weak.mp g.first).first.mp c).first
    exact ((Seq.mp.liftTree coordinates).mp u).mp g.second
  exact (Seq.gen 70 v.intro (fresh (by decide))).intro.proof

/-- A positive cell has its first coordinate in the support. -/
def firstCoord : Rule (support Height.B 119) (imp (cell Height.B) (mem 15 119)) := by
  let Γ := [cell Height.B,support Height.B 119]
  have s : Seq Γ (support Height.B 119) := Seq.top.weak
  have a : Seq Γ (imp (mem 7 Height.B) (supported 7 119)) := s.inst 7 (by decide)
  have u : Seq Γ (cell Height.B) := Seq.top
  have r : Seq Γ (mem 15 119) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let t := conj (mem 7 Height.B) (pairAt 7)
    have h : Seq (t::Γ) t := Seq.top
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    have i : Seq (outer 7::t::Γ) (outer 7) := Seq.top
    apply Seq.obtainEx i.second _ (fresh (by decide)) (by decide)
    let Δ := inner 7::outer 7::t::Γ
    have j : Seq Δ (inner 7) := Seq.top
    have v : Seq Δ (iff (mem 8 7) (imp (neg (eq 8 8)) (eq 8 9))) := j.second.inst 8 (by decide)
    have w : Seq Δ (iff (mem 15 8) (eq 15 15)) := i.first.weak.inst 15 (by decide)
    have m := v.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 8)) Seq.top))
    have b : Seq Δ (imp (mem 8 7) (all 72 (imp (mem 72 8) (mem 72 119)))) :=
      (a.weak.weak.weak.mp h.first.weak.weak).inst 8 (by decide)
    have c : Seq Δ (imp (mem 15 8) (mem 15 119)) := (b.mp m).inst 15 (by decide)
    exact c.mp (w.second.mp (Seq.ax (.refl 15)))
  exact r.intro.intro.proof

end LTF.UG3.Big
