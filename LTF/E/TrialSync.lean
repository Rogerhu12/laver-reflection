import LTF.E.VisitEdge

/-! From the evaluated trial formulas to a synchronized chain. The
fixed-width outer digits also control every coordinate above H. -/
namespace LTF.E.Coded

open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (var)
open Laver.Certificate (digit)
open LTF.D.Internal

set_option maxRecDepth 4096

variable {n : Nat}

theorem block_above {s H X i j : Nat} (hs : 0 < s) (hj : H < j) :
    block s H X i j = 0 := by
  have h : digit (s^(H+1)) X i < s^j :=
    Nat.lt_of_lt_of_le (digit_lt (Nat.pow_pos hs) X i) (Nat.pow_le_pow_right hs hj)
  change (digit (s^(H+1)) X i / s^j) % s = 0
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

theorem trialUsable (ρ : Env n) (len H s M B X : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hb : (Supply.column H s B).eval ρ) (hu : (Supply.usable len H s M B X).eval ρ) :
    ∀ i, i ≤ len.eval ρ → Edge (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (B.eval ρ))
      (block (s.eval ρ) (H.eval ρ) (X.eval ρ) i) := by
  rw [Supply.usable,below_eval] at hu
  intro i hi
  have a := hu i (Nat.lt_succ_of_le hi)
  rw [Form.eval_ex] at a
  obtain ⟨u,hu⟩ := a
  let σ := push u (push i ρ)
  have hr : 0 < (Supply.radix s.lift.lift H.lift.lift).eval σ := by
    simp only [σ,Supply.radix,Term.eval,Term.eval_lift]; exact Nat.pow_pos hs
  rw [Form.eval_and,Form.eval_and,read_eval _ _ _ _ _ hr] at hu
  have eq : digit ((s.eval ρ)^(H.eval ρ+1)) (X.eval ρ) i = u := by
    have h := hu.1
    simp only [σ,Supply.radix,Laver.Arith.next,Term.eval,Term.eval_lift] at h
    exact h
  have hs' : 0 < s.lift.lift.eval σ := by simpa only [σ,Term.eval_lift] using hs
  have hm' : Certificate.Valid (2^s.lift.lift.eval σ) (M.lift.lift.eval σ) := by
    simpa only [σ,Term.eval_lift] using hm
  have hb' : (Supply.column H.lift.lift s.lift.lift B.lift.lift).eval σ := by
    rw [column_eval _ _ _ _ hs']
    simpa only [σ,Term.eval_lift] using (column_eval ρ H s B hs).mp hb
  have st := step_eval σ H.lift.lift s.lift.lift M.lift.lift B.lift.lift (var 0) hs' hm'
  rw [stepF,Form.eval_and,Form.eval_and] at st
  have e := st.mp ⟨hb',hu.2⟩
  simp only [σ,Term.eval_lift] at e
  unfold block
  rw [eq]
  exact e

private theorem trialMoved (ρ : Env n) (H s M P U V : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hp : P.eval ρ < 2^s.eval ρ)
    (gu : Good (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (U.eval ρ)))
    (gv : Good (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (V.eval ρ)))
    (he : (Supply.moved H s M P U V).eval ρ) :
    Edge (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (U.eval ρ)) (digit (s.eval ρ) (V.eval ρ)) ∧
      ∀ j, j ≤ H.eval ρ → act (s.eval ρ) (P.eval ρ) (digit (s.eval ρ) (U.eval ρ) j) =
        digit (s.eval ρ) (V.eval ρ) j := by
  rw [Supply.moved, Form.eval_and, below_eval] at he
  have st := step_eval ρ H s M U V hs hm
  rw [stepF,Form.eval_and,Form.eval_and] at st
  refine ⟨st.mp
    ⟨(column_eval ρ H s U hs).mpr gu,(column_eval ρ H s V hs).mpr gv,he.1⟩,?_⟩
  intro j hj
  have k := (hit_eval (push j ρ) s.lift M.lift P.lift U.lift V.lift (var 0)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hp)).mp (he.2 j (Nat.lt_succ_of_le hj))
  simp only [Term.eval_lift] at k
  exact k

theorem trialSync (ρ : Env n) (len H s M B P X : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hp : P.eval ρ < 2^s.eval ρ)
    (hf : Fix (s.eval ρ) (P.eval ρ) (digit (s.eval ρ) (B.eval ρ) (H.eval ρ)+1))
    (hb : (Supply.column H s B).eval ρ) (hu : (Supply.usable len H s M B X).eval ρ)
    (he : (Supply.chain len H s M P X).eval ρ) :
    Sync (s.eval ρ) (H.eval ρ) (len.eval ρ) (digit (s.eval ρ) (B.eval ρ)) (P.eval ρ)
      (block (s.eval ρ) (H.eval ρ) (X.eval ρ)) := by
  have usable := trialUsable ρ len H s M B X hs hm hb hu
  rw [Supply.chain,below_eval] at he
  let a := digit ((s.eval ρ)^(H.eval ρ+1)) (X.eval ρ)
  let T := block (s.eval ρ) (H.eval ρ) (X.eval ρ)
  have both (i : Nat) (hi : i < len.eval ρ) :
      Edge (s.eval ρ) (H.eval ρ) (T i) (T (i+1)) ∧
        ∀ j, j ≤ H.eval ρ → act (s.eval ρ) (P.eval ρ) (T i j) = T (i+1) j := by
    have e := he i hi
    have hr : 0 < (Supply.radix s.lift H.lift).eval (push i ρ) := by
      simp only [Supply.radix,Term.eval,Term.eval_lift]; exact Nat.pow_pos hs
    rw [adj_eval _ _ _ _ _ hr] at e
    simp only [Supply.radix,Laver.Arith.next,Term.eval,Term.eval_lift] at e
    have k := trialMoved (push (a (i+1)) (push (a i) (push i ρ)))
      H.lift.lift.lift s.lift.lift.lift M.lift.lift.lift P.lift.lift.lift (var 1) (var 0)
      (by simpa only [Term.eval_lift] using hs)
      (by simpa only [Term.eval_lift] using hm)
      (by simpa only [Term.eval_lift] using hp)
    simp only [Term.eval_lift] at k
    exact k (usable i (Nat.le_of_lt hi)).dst (usable (i+1) hi).dst e
  refine ⟨hp,hf,usable,fun i hi => (both i hi).1,?_⟩
  intro i hi
  funext j
  by_cases hj : j ≤ H.eval ρ
  · exact (both i hi).2 j hj
  unfold image
  rw [block_above hs (Nat.lt_of_not_le hj),block_above hs (Nat.lt_of_not_le hj)]
  exact hf 0 (Nat.zero_lt_succ _)

end LTF.E.Coded
