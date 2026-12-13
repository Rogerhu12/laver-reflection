/- Adapted for the G14 column construction from LTF/UG3/FixLevel.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Membership

/-! A single step of the fixed-stage argument. If the entire smaller
    level is fixed, membership comparison identifies a subset with
    its image as soon as both subsets lie in that level's power set. -/
namespace LTF.UG2.Column.Fix
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Height (D F)
open EntryCanon (query)
open RankRule (H sub)
set_option maxRecDepth 4096

theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def point (x : Nat) := conj (mem x D) (edge F x x)
def fixed (v : Nat) := all 60 (imp (mem 60 v) (point 60))
def good (i : Nat) := all 3 (imp (query H i 3) (fixed 3))
def below (i : Nat) := all 61 (imp (mem 61 i) (good 61))
def localAt (v : Nat) := all 60 (all 63 (imp (mem 60 D) (imp (edge F 60 63)
  (imp (sub 60 v) (sub 63 v)))))
def stable := all 61 (all 62 (imp (mem 61 27) (imp (query H 61 62) (localAt 62))))

private def same := conj (fixed 62) (conj (mem 60 D) (conj (edge F 60 63)
  (conj (sub 60 62) (sub 63 62))))
private def comparison : Rule (MapCells.members F) (imp same (eq 63 60)) := by
  let Γ := [same,MapCells.members F]
  have a : Seq Γ same := Seq.top
  have h : Seq Γ (MapCells.members F) := Seq.top.weak
  have u : Seq Γ (imp (mem 2 62) (point 2)) := a.first.inst 2 (by decide)
  have r : Seq Γ (imp (conj (mem 2 D) (mem 60 D))
      (imp (conj (edge F 2 2) (edge F 60 63)) (iff (mem 2 60) (mem 2 63)))) :=
    (((h.inst 2 (by decide)).inst 60 (by decide)).inst 2 (by decide)).inst 63 (by decide)
  have b := a.second.second.second
  have x : Seq Γ (imp (mem 2 60) (mem 2 62)) := b.first.inst 2 (by decide)
  have y : Seq Γ (imp (mem 2 63) (mem 2 62)) := b.second.inst 2 (by decide)
  have e : Seq Γ (imp (mem 2 62) (iff (mem 2 60) (mem 2 63))) := by
    have p : Seq (mem 2 62::Γ) (point 2) := u.weak.mp Seq.top
    exact ((r.weak.mp (Seq.pair p.first a.second.first.weak)).mp
      (Seq.pair p.second a.second.second.first.weak)).intro
  have f : Seq Γ (iff (mem 2 60) (mem 2 63)) := Seq.pair
    (Seq.intro ((e.weak.mp (x.weak.mp Seq.top)).first.mp Seq.top))
    (Seq.intro ((e.weak.mp (y.weak.mp Seq.top)).second.mp Seq.top))
  have z : Seq Γ (imp (all 2 (iff (mem 2 60) (mem 2 63))) (eq 60 63)) :=
    ((Seq.ax .ext).inst 60 (by decide)).inst 63 (by decide)
  have k := z.mp (Seq.gen 2 f (fresh (by decide)))
  have e' : Seq Γ (eq 63 60) := by
    apply Seq.raa (Seq.ax (.refl 63))
    exact eqMove k.weak (Seq.top (p := neg (eq 63 60))) rfl
  exact e'.intro.intro.proof

def background := conj RankBridge.raw (conj (query H 27 D)
  (conj (MapCells.members F) (conj Square.onDomain stable)))
private def smaller := RankPair.earlier 1 60 61 62
private def part := conj background (conj (RankRule.sub 1 27) (below 1))

private def domain : Rule part (imp smaller (mem 60 D)) := by
  let Γ := [smaller,part]
  have a : Seq Γ part := Seq.top.weak
  have b : Seq Γ smaller := Seq.top
  have r : Seq Γ (imp (query H 27 D) (RankPair.rule 27 D)) :=
    (a.first.first.inst 27 (by decide)).inst D (by decide)
  have y : Seq Γ (iff (mem 60 D) (RankPair.test 27 60)) :=
    (r.mp a.first.second.first).inst 60 (by decide)
  have p : Seq Γ (imp (mem 61 1) (mem 61 27)) := a.second.first.inst 61 (by decide)
  have z := Seq.witness 61 (Seq.witness 62 (Seq.pair (p.mp b.first) b.second))
  exact (y.second.mp (Alpha.convert z (by decide))).intro.intro.proof

private def liftPoint : Rule part (imp smaller (point 60)) := by
  let Γ := [smaller,part]
  have a : Seq Γ part := Seq.top.weak
  have b : Seq Γ smaller := Seq.top
  have d := ((Seq.mp.liftTree domain).mp a).mp b
  have h : Seq Γ (imp (query H 61 62) (fixed 62)) :=
    (a.second.second.spec.mp b.first).inst 62 (by decide)
  have v := h.mp b.second.first
  have p : Seq Γ (imp (mem 61 1) (mem 61 27)) := a.second.first.inst 61 (by decide)
  have u := (a.first.second.second.second.second.spec.spec.mp (p.mp b.first)).mp b.second.first
  have t : Seq Γ (imp (mem 60 D) (ex 123 (edge F 60 123))) :=
    a.first.second.second.second.first.inst 60 (by decide)
  have q : Seq Γ (ex 63 (edge F 60 63)) := Alpha.convert (t.mp d) (by decide)
  have z : Seq Γ (edge F 60 60) := by
    apply Seq.obtainEx q _ (fresh (by decide)) (by decide)
    have f : Seq (edge F 60 63::Γ) (edge F 60 63) := Seq.top
    have g := (((u.spec.spec.mp d).weak.mp f).mp b.second.second.weak)
    have k := ((Seq.mp.liftTree comparison).mp a.first.second.second.first.weak).mp
      (Seq.pair v.weak (Seq.pair d.weak (Seq.pair f (Seq.pair b.second.second.weak g))))
    exact eqMove k f (by decide)
  exact (Seq.pair d z).intro.intro.proof

def step : Rule background (imp (sub 1 27) (imp (below 1) (good 1))) := by
  let Γ := [mem 60 3,query H 1 3,below 1,sub 1 27,background]
  have h : Seq Γ background := Seq.top.weak.weak.weak.weak
  have d : Seq Γ part := Seq.pair h (Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak)
  have s : Seq Γ (iff (mem 60 3) (RankPair.test 1 60)) :=
    (h.first.spec.spec.mp Seq.top.weak).inst 60 (by decide)
  have p : Seq Γ (ex 61 (ex 62 smaller)) := Alpha.convert (s.first.mp Seq.top) (by decide)
  have v : Seq Γ (point 60) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree liftPoint).mp d.weak.weak).mp Seq.top
  have t := Seq.gen 60 v.intro (fresh (by decide))
  exact (Seq.gen 3 t.intro (fresh (by decide))).intro.intro.intro.proof

end LTF.UG2.Column.Fix
