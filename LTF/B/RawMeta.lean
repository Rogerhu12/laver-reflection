import LTF.B.Ar
import LTF.B.Width

namespace LTF.B.Raw

/-- Shift the accumulator past a line code. Subtracting the result for the
empty suffix leaves precisely the shifted contribution of the old suffix. -/
private theorem shift_width (d w : Nat) :
    cons d w - cons d 0 = 2^(d+1) * w := by
  rw [cons, cons, Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.add_sub_cancel,
    Nat.pow_succ, Nat.mul_assoc]

/-- The accumulator has three fields, remaining tape, width and line count.
Reaching the empty tape makes the transition stationary. -/
private def advanceMeta : A :=
  let d := A.id.hd
  let w := A.id.tl.hd
  let l := A.id.tl.tl
  let shift := A.sub (A.pair d.hd w) (A.pair d.hd (A.lit 0))
  A.ite d (A.lit 0) A.id (A.pair d.tl (A.pair shift (A.add l (A.lit 1))))

private theorem meta_step (d r w l : Nat) :
    advanceMeta.run (cons (cons d r) (cons w l)) =
      cons r (cons (2^(d+1) * w) (l+1)) := by
  simp [advanceMeta, shift_width]

private theorem collect_meta (p : Tape) (w l fuel : Nat) (h : tapeCode p ≤ fuel) :
    iterN advanceMeta.run (cons (tapeCode p) (cons w l)) fuel =
      cons 0 (cons (width p * w) (p.length + l)) := by
  induction p generalizing w l fuel with
  | nil =>
    simp only [tapeCode, encList, width, Nat.one_mul, List.length_nil, Nat.zero_add]
    exact iterN_fixed (by simp [advanceMeta]) fuel
  | cons a p ih =>
    rw [tapeCode_cons] at h
    have ht := Nat.lt_of_lt_of_le (right_lt_cons a.code (tapeCode p)) h
    cases fuel with
    | zero => omega
    | succ i =>
      rw [iterN_step, tapeCode_cons, meta_step, ih _ _ _ (Nat.le_of_lt_succ ht),
        width, List.length_cons, Nat.mul_comm (2^(a.code+1)) (width p), Nat.mul_assoc]
      rw [Nat.add_assoc, Nat.add_comm 1 l]

/-- Recompute the auxiliary record fields from just the proof code. -/
def «meta» : A :=
  (A.iter advanceMeta (A.pair A.id (A.pair (A.lit 1) (A.lit 0))) A.id).tl

theorem meta_run (p : Tape) : «meta».run (tapeCode p) = cons (width p) p.length := by
  simp only [«meta», A.run_tl, A.run_iter, A.run_pair, A.run_lit, A.run_id,
    collect_meta p 1 0 _ (Nat.le_refl _), tl_cons, Nat.mul_one, Nat.add_zero]

theorem meta_iff (d w l : Nat) (p : Tape) (hd : d = tapeCode p) :
    «meta».run d = cons w l ↔ w = width p ∧ l = p.length := by
  rw [hd, meta_run, cons_inj]
  exact and_congr eq_comm eq_comm

end LTF.B.Raw
