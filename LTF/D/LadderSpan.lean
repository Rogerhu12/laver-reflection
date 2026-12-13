import LTF.D.LadderInduction

/-! Fixed finite gaps, uniformly in the arithmetic index j.
Only the four-column spacing is fixed at the meta level. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Coordinates (transport)
open LTF.D.Internal.Supply (edge)

variable {n m : Nat} {Γ : Context n} {K H s M B J U V j t a : Term n}

def tick : Nat → Term n → Term n
  | 0, j => j
  | k+1, j => Laver.Arith.next (tick k j)

theorem tickSub (k : Nat) (j : Term n) (σ : Laver.Arith.Sub n m) :
    (tick k j).sub σ = tick k (j.sub σ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tick, Laver.Arith.next, Term.sub, ih]

theorem tickLift (k : Nat) (j : Term n) : (tick k j).lift = tick k j.lift := by
  rw [← shiftEq, tickSub, shiftEq]

theorem tickPlus (k : Nat) (j : Term n) : Proof Γ (.eq (add j (tick k (num 0))) (tick k j)) := by
  induction k with
  | zero => exact .base (.add0 j)
  | succ k ih => exact tr (.base (.addS j (tick k (num 0)))) (addR (num 1) ih)

theorem rungChange (e : Proof Γ (.eq j t)) (u : Proof Γ (rung H s B j U)) :
    Proof Γ (rung H s B t U) := by
  have h := Proof.replace (rung H.lift s.lift B.lift (var 0) U.lift) e
  simp only [Form.inst, rungSub, Term.sub, unplug] at h
  exact h u

theorem coveredChange (e : Proof Γ (.eq j t)) (r : Proof Γ (covered K H j)) :
    Proof Γ (covered K H t) := by
  have h := Proof.replace (covered K.lift H.lift (var 0)) e
  simp only [Form.inst, coveredSub, Term.sub, unplug] at h
  exact h r

theorem coveredDrop (k : Nat) (h : Proof Γ (covered K H (tick k j))) :
    Proof Γ (covered K H j) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (coveredPrev (j := tick k j) h)

theorem LadderData.combineLinks {W : Term n} (d : LadderData Γ K H s M B J)
    (l : Proof Γ (linked H s M B U V)) (r : Proof Γ (linked H s M B V W)) :
    Proof Γ (linked H s M B U W) :=
  .pair l.fst (.pair r.snd.fst (chainEdge d.levels d.table l.fst.fst r.fst.fst
    r.snd.fst.fst l.snd.snd r.snd.snd))

theorem LadderData.span (d : LadderData Γ K H s M B J) (k : Nat)
    (h : Proof Γ (covered K H (tick (k+1) j))) (u : Proof Γ (rung H s B j U))
    (v : Proof Γ (rung H s B (tick (k+1) j) V)) : Proof Γ (linked H s M B U V) := by
  induction k generalizing n with
  | zero => exact useLaw (d.adjacent j) h u v
  | succ k ih =>
    let p := rung H.lift s.lift B.lift (tick (k+1) j.lift) (var 0)
    have l := coveredPrev (j := tick (k+1) j) h
    have x := getRung d.table d.col l
    rw [tickLift] at x
    apply Proof.exE (p := p) x
    rw [linkedLift]
    have e := d.up.more p
    have r := Proof.here p (raiseCtx Γ)
    have z := raiseCovered h
    have w := raiseRung v
    rw [tickLift] at z w
    have y := coveredPrev (j := tick (k+1) j.lift) (z.more p)
    have first := ih e y ((raiseRung u).more p) r
    have last := useLaw (e.adjacent (tick (k+1) j.lift)) (z.more p) r (w.more p)
    exact e.combineLinks first last

theorem fourTransport
    (p : Proof Γ (shifts K s M B (Laver.Arith.next H) (offset H (tick 4 (num 0))) a))
    (h : Proof Γ (covered K H (tick 4 j))) (u : Proof Γ (rung H s B j U))
    (v : Proof Γ (rung H s B (tick 4 j) V)) : Proof Γ (transport H s M a U V) := by
  have e := sym (tickPlus (Γ := Γ) 4 j)
  exact sumTransport p (coveredChange e h) u (rungChange e v)

end LTF.D.Internal.Exact
