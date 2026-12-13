import LTF.D.Six
import LTF.D.Cells

/-! Standard-model interpretation of the indexed row formulas. -/
namespace LTF.D.Internal

open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (var num)
open Laver.Certificate (digit)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {n : Nat}

theorem digit_lt {s : Nat} (hs : 0 < s) (z i : Nat) : digit s z i < s :=
  Nat.mod_lt _ hs

theorem hit_eval (ρ : Env n) (s M q U T i : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ) :
    (hitF s M q U T i).eval ρ ↔
      act (s.eval ρ) (q.eval ρ) (digit (s.eval ρ) (U.eval ρ) (i.eval ρ)) =
        digit (s.eval ρ) (T.eval ρ) (i.eval ρ) := by
  simp (disch := first | simpa only [Term.eval_lift] using hs
    | simpa only [Term.eval_lift] using hm | simpa only [Term.eval_lift] using hq)
    only [hitF, Form.eval_ex, Form.eval_and, read_eval, action_eval, Term.eval_lift, Term.eval]
  change (∃ x y, digit (s.eval ρ) (U.eval ρ) (i.eval ρ) = x ∧
    digit (s.eval ρ) (T.eval ρ) (i.eval ρ) = y ∧ x < s.eval ρ ∧ y < s.eval ρ ∧
    act (s.eval ρ) (q.eval ρ) x = y) ↔ _
  constructor
  · rintro ⟨x,y,rfl,rfl,_,_,h⟩
    exact h
  · intro h
    exact ⟨_,_,rfl,rfl,digit_lt hs _ _,digit_lt hs _ _,h⟩

theorem guard_eval (ρ : Env n) (s M q T r : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ) :
    (guardF s M q T r).eval ρ ↔
      act (s.eval ρ) (q.eval ρ) (digit (s.eval ρ) (T.eval ρ) (r.eval ρ)) ≤
        digit (s.eval ρ) (T.eval ρ) (r.eval ρ + 1) := by
  simp (disch := first | simpa only [Term.eval_lift] using hs
    | simpa only [Term.eval_lift] using hm | simpa only [Term.eval_lift] using hq)
    only [guardF, Form.eval_ex, Form.eval_and, read_eval, action_eval, Form.eval,
      Term.eval_lift, Laver.Arith.next, Term.eval]
  change (∃ x y z, digit (s.eval ρ) (T.eval ρ) (r.eval ρ) = x ∧
    digit (s.eval ρ) (T.eval ρ) (r.eval ρ + 1) = y ∧
    (x < s.eval ρ ∧ z < s.eval ρ ∧ act (s.eval ρ) (q.eval ρ) x = z) ∧ ¬ y < z) ↔ _
  constructor
  · rintro ⟨x,y,z,rfl,rfl,⟨_,_,rfl⟩,h⟩
    exact Nat.le_of_not_gt h
  · intro h
    exact ⟨_,_,_,rfl,rfl,⟨digit_lt hs _ _,Nat.lt_of_le_of_lt h (digit_lt hs _ _),rfl⟩,
      Nat.not_lt_of_ge h⟩

def Prefix (s q U T r : Nat) : Prop :=
  (∀ i, i ≤ r → act s q (digit s U i) = digit s T i) ∧
    act s q (digit s T r) ≤ digit s T (r+1)

theorem prefix_eval (ρ : Env n) (s M q U T r : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q.eval ρ < 2^s.eval ρ) :
    (prefixF s M q U T r).eval ρ ↔
      Prefix (s.eval ρ) (q.eval ρ) (U.eval ρ) (T.eval ρ) (r.eval ρ) := by
  rw [prefixF, Form.eval_and, below_eval, guard_eval _ _ _ _ _ _ hs hm hq, Prefix]
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  have k := hit_eval (push i ρ) s.lift M.lift q.lift U.lift T.lift (var 0)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift] using hq)
  simp only [Term.eval_lift, Term.eval] at k
  rw [k]
  simp only [Laver.Arith.next, Term.eval] <;>
    exact ⟨fun h hi => h (Nat.lt_succ_of_le hi), fun h hi => h (Nat.le_of_lt_succ hi)⟩

theorem payload_eval (ρ : Env n) (s M U T : Term n) (i q : Nat)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q < 2^s.eval ρ) :
    (payload s M U T).eval (push q (push i ρ)) ↔
      Prefix (s.eval ρ) q (U.eval ρ) (T.eval ρ) i := by
  have h := prefix_eval (push q (push i ρ)) s.lift.lift M.lift.lift (var 0)
    U.lift.lift T.lift.lift (var 1)
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift, Term.eval] using hq)
  simp only [Term.eval_lift, Term.eval] at h
  exact h

theorem fixing_eval (ρ : Env n) (s M a : Term n) (q : Nat)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hq : q < 2^s.eval ρ) (ha : a.eval ρ ≤ s.eval ρ) :
    (fixesF s.lift M.lift (var 0) a.lift).eval (push q ρ) ↔
      Fix (s.eval ρ) q (a.eval ρ) := by
  have h := fixes_eval (push q ρ) s.lift M.lift (var 0) a.lift
    (by simpa only [Term.eval_lift] using hs)
    (by simpa only [Term.eval_lift] using hm)
    (by simpa only [Term.eval_lift, Term.eval] using hq)
    (by simpa only [Term.eval_lift] using ha)
  simp only [Term.eval_lift, Term.eval] at h
  exact h

theorem fixedRow_eval (ρ : Env n) (s M a : Term n) (q : Nat)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (ha : a.eval ρ ≤ s.eval ρ) :
    (fixedRow s M a).eval (push q ρ) ↔ q < 2^s.eval ρ ∧ Fix (s.eval ρ) q (a.eval ρ) := by
  rw [fixedRow, Form.eval_and]
  simp only [Form.eval, Term.eval, two, Term.eval_lift]
  exact ⟨fun h => ⟨h.1,(fixing_eval ρ s M a q hs hm h.1 ha).mp h.2⟩,
    fun h => ⟨h.1,(fixing_eval ρ s M a q hs hm h.1 ha).mpr h.2⟩⟩

theorem witnesses_eval (ρ : Env n) (H s M a U T : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (ha : a.eval ρ = digit (s.eval ρ) (U.eval ρ) 0) :
    (witnessesF H s M a U T).eval ρ ↔ ∀ r, r < H.eval ρ → ∃ q,
      Witness (s.eval ρ) r (digit (s.eval ρ) (U.eval ρ)) (digit (s.eval ρ) (T.eval ρ)) q := by
  have le : a.eval ρ ≤ s.eval ρ := by rw [ha]; exact Nat.le_of_lt (digit_lt hs _ _)
  rw [witnessesF, below_eval]
  apply forall_congr'
  intro r
  refine imp_congr Iff.rfl ?_
  rw [Form.eval_ex]
  apply exists_congr
  intro q
  rw [Form.eval_and, Form.eval_sub, Sub.pull_up, Sub.pull_shift, fixedRow_eval _ _ _ _ _ hs hm le, ha]
  constructor
  · rintro ⟨⟨hq,hf⟩,h⟩
    have d := (payload_eval ρ s M U T r q hs hm hq).mp h
    exact ⟨hq,hf,d.1,d.2⟩
  · intro h
    exact ⟨⟨h.small,h.fix⟩,(payload_eval ρ s M U T r q hs hm h.small).mpr ⟨h.agree,h.guard⟩⟩

theorem eligible_eval (ρ : Env n) (s M base a U T : Term n) (p : Nat)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ))
    (hb : base.eval ρ < s.eval ρ)
    (ha : a.eval ρ = digit (s.eval ρ) (U.eval ρ) 0) :
    (eligibleF s M base a U T).eval ρ ↔
      Eligible (s.eval ρ) (base.eval ρ) (digit (s.eval ρ) (T.eval ρ))
        ⟨p,fun i => digit (s.eval ρ) (U.eval ρ) i.val⟩ := by
  have le : a.eval ρ ≤ s.eval ρ := by rw [ha]; exact Nat.le_of_lt (digit_lt hs _ _)
  rw [eligibleF, Form.eval_ex, Eligible]
  apply exists_congr
  intro q
  rw [Form.eval_and, fixedRow_eval _ _ _ _ _ hs hm le, ha, Form.eval_and, atIndex,
    Form.eval_sub, Sub.pull_up, Sub.pull_plug]
  have bq (hq : q < 2^s.eval ρ) := fixing_eval ρ s M (Laver.Arith.next base) q hs hm hq
    (show base.eval ρ + 1 ≤ s.eval ρ from hb)
  constructor
  · rintro ⟨⟨hq,hf⟩,hfix,hp⟩
    have d := (payload_eval ρ s M U T 5 q hs hm hq).mp hp
    exact ⟨⟨hq,(bq hq).mp hfix⟩,hf,fun i => d.1 i.val (Nat.le_of_lt_succ i.isLt),d.2⟩
  · intro h
    refine ⟨⟨h.allowed.1,h.fixed⟩,(bq h.allowed.1).mpr h.allowed.2,
      (payload_eval ρ s M U T 5 q hs hm h.allowed.1).mpr ⟨?_,h.guard⟩⟩
    intro i hi
    exact h.hit ⟨i,Nat.lt_succ_of_le hi⟩

end LTF.D.Internal
