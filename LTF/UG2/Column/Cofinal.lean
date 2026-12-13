/- Adapted for the G14 column construction from LTF/UG3/Cofinal.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Raise
import LTF.UG2.Column.Limit

/-! Reflection of just the transitivity and no-last-point tests
    suffices. Once the reflected ordinal lies below gamma, it inherits
    linearity from gamma. The specified lower bound witnesses nonemptiness. -/
namespace LTF.UG2.Column.Cofinal
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open RankRule (H)
open Height (D)
open Interpolation (higher lim cofinal)
set_option maxRecDepth 8192

def unbounded (x : Nat) := all 33 (imp (mem 33 x) (ex 34 (conj (mem 34 x) (mem 33 34))))
def tall (x : Nat) := conj (RankHeight.ordinal x) (unbounded x)
def witness := conj (mem 116 D) (conj (mem 102 116) (tall 116))
def internal := all 102 (imp (mem 102 27) (ex 116 witness))
def order := conj (RankHeight.frame 27) (LimitPair.down.change 30 27)
private def facts := conj order (RankHeight.test 27 D)

private def fromRank : Rule (conj order Square.readyRank) facts := by
  let p := conj order Square.readyRank
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (imp (conj (RankHeight.frame 27) (conj (LimitPair.down.change 30 27)
      RankBridge.raw)) (RankHeight.good 27)) :=
    (Seq.mp.liftTree (.generalize 30 RankHeight.derive)).inst 27 (by decide)
  have w := u.mp (Seq.pair h.first.first (Seq.pair h.first.second h.second.first.first))
  have v : Seq [p] (imp (EntryCanon.query H 27 D) (RankHeight.test 27 D)) :=
    w.inst D (by decide)
  exact (Seq.pair h.first (v.mp h.second.first.second.first)).intro.proof

private def atGamma : Rule layered facts := by
  have h : Seq [layered] layered := Seq.top
  have o := h.second.first.first.first
  have a : Seq [layered] (Endpoint.trans 27) := Alpha.convert o.first (by decide)
  have b : Seq [layered] (RankHeight.linear 27) := Alpha.convert o.second.second (by decide)
  have c : Seq [layered] (LimitPair.down.change 30 27) := Alpha.convert o.second.first (by decide)
  have t := Seq.pair (Seq.pair a b) c
  have v : Seq [layered] facts := by
    apply Seq.obtainEx ((Seq.mp.liftTree Square.ranksAt).mp h) _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    exact (Seq.mp.liftTree fromRank).mp (Seq.pair t.weak Seq.top)
  exact v.intro.proof

def indexTest : Rule layered (RankHeight.test 27 D) := by
  have s : Seq [layered] facts := ⟨atGamma⟩
  exact s.second.intro.proof

private def inheritOrder : Rule order (imp (mem 116 27) (RankHeight.linear 116)) := by
  let Γ := [mem 116 27,order]
  have h : Seq Γ order := Seq.top.weak
  have a : Seq Γ (imp (mem 116 27) (all 41 (imp (mem 41 116) (mem 41 27)))) :=
    h.first.first.inst 116 (by decide)
  have b : Seq Γ (imp (mem 34 116) (mem 34 27)) := (a.mp Seq.top).inst 34 (by decide)
  have c : Seq Γ (imp (mem 35 116) (mem 35 27)) := (a.mp Seq.top).inst 35 (by decide)
  let p := conj (mem 34 116) (mem 35 116)
  have v : Seq (p::Γ) p := Seq.top
  have z := h.first.second.spec.spec.weak.mp (Seq.pair (b.weak.mp v.first) (c.weak.mp v.second))
  have f := Seq.gen 35 z.intro (LTF.U1.Junk.clearSlots (by decide))
  exact (Seq.gen 34 f (LTF.U1.Junk.clearSlots (by decide))).intro.intro.proof

private def limitTest := conj (conj (Endpoint.trans 116) (conj
  (all 64 (imp (mem 64 116) (Endpoint.trans 64))) (RankHeight.linear 116)))
  (conj (neg (vacuous 116)) (unbounded 116))

private def identify : Rule facts (imp witness higher) := by
  let Γ := [witness,facts]
  have a : Seq Γ facts := Seq.top.weak
  have b : Seq Γ witness := Seq.top
  have t : Seq Γ (imp (mem 116 D) (imp (RankHeight.ordinal 116) (mem 116 27))) :=
    a.second.inst 116 (by decide)
  have w := b.second.second
  have d := (t.mp b.first).mp w.first
  have v := ((Seq.mp.liftTree inheritOrder).mp a.first).mp d
  have n : Seq Γ (neg (vacuous 116)) := by
    apply Seq.deny b.second.first.weak
    exact (Seq.top (p := vacuous 116)).inst 102 (by decide)
  have s : Seq Γ limitTest := Seq.pair (Seq.pair w.first.first (Seq.pair w.first.second v))
    (Seq.pair n w.second)
  have z := (Seq.mp.liftTree (Alpha.sound 64 limitTest lim (by decide))).mp s
  exact (Seq.pair b.second.first (Seq.pair d z)).intro.intro.proof

def read : Rule layered (imp internal cofinal) := by
  let Γ := [mem 102 27,internal,layered]
  have l : Seq Γ layered := Seq.top.weak.weak
  have h : Seq Γ internal := Seq.top.weak
  have r := (Seq.mp.liftTree identify).mp ((Seq.mp.liftTree atGamma).mp l)
  have z : Seq Γ (ex 116 higher) := by
    apply Seq.obtainEx (h.spec.mp Seq.top) _ (LTF.U1.Junk.clearSlots (by decide)) (by decide)
    exact Seq.witness 116 (r.weak.mp Seq.top)
  exact (Seq.gen 102 z.intro (LTF.U1.Junk.clearSlots (by decide))).intro.intro.proof

end LTF.UG2.Column.Cofinal
