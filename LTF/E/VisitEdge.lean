import LTF.D.Meaning
import LTF.D.Checker
import LTF.E.Reading

/-! Interpreting the arithmetic tests for two coded columns. An edge
includes the column checks at both ends in addition to the row checks. -/
namespace LTF.E.Coded

open Laver Laver.Arith Laver.Columns
open Laver.Arith.Term (var num)
open Laver.Certificate (digit)
open LTF.D.Internal

set_option maxRecDepth 4096

variable {n : Nat}

theorem adj_eval (ρ : Env n) (D X i : Term n) (R : Form (n+2))
    (hd : 0 < D.eval ρ) :
    (Supply.adjacent D X i R).eval ρ ↔ R.eval
      (push (digit (D.eval ρ) (X.eval ρ) (i.eval ρ+1))
        (push (digit (D.eval ρ) (X.eval ρ) (i.eval ρ)) ρ)) := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption))
    only [Supply.adjacent, Form.eval_ex, Form.eval_and, read_eval,
      Term.eval_lift, Laver.Arith.next, Term.eval]
  change (∃ a b, digit (D.eval ρ) (X.eval ρ) (i.eval ρ) = a ∧
    digit (D.eval ρ) (X.eval ρ) (i.eval ρ+1) = b ∧ R.eval (push b (push a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,rfl,rfl,r⟩; exact r
  · exact fun r => ⟨_,_,rfl,rfl,r⟩

private theorem good_adj {s H U : Nat} (hs : 0 < s) :
    (∀ i, i < H → digit s U i < digit s U (i+1)) ↔ Good s H (digit s U) := by
  refine ⟨fun f => ⟨digit_lt hs _ _,?_⟩,
    fun h i hi => h.strict i (i+1) (Nat.lt_succ_self _) hi⟩
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i; exact f _ hj
    exact Nat.lt_trans (ih (by omega) (by omega)) (f _ hj)

theorem column_eval (ρ : Env n) (H s U : Term n) (hs : 0 < s.eval ρ) :
    (Supply.column H s U).eval ρ ↔ Good (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (U.eval ρ)) := by
  rw [Supply.column, below_eval, ← good_adj hs]
  apply forall_congr'
  intro i
  apply imp_congr Iff.rfl
  rw [adj_eval _ _ _ _ _ (by simpa only [Term.eval_lift] using hs)]
  simp only [Term.eval_lift, Term.eval, Form.eval] <;> rfl

def stepF (H s M U V : Term n) : Form n :=
  .and (Supply.column H s U) (.and (Supply.column H s V) (Supply.edge H s M U V))

theorem step_eval (ρ : Env n) (H s M U V : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    (stepF H s M U V).eval ρ ↔
      Edge (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (U.eval ρ)) (digit (s.eval ρ) (V.eval ρ)) := by
  rw [stepF, Form.eval_and, column_eval _ _ _ _ hs, Form.eval_and, column_eval _ _ _ _ hs]
  simp (disch := (simp only [Term.eval_lift] <;> assumption))
    only [Supply.edge, Form.eval_ex, Form.eval_and, read_eval, Term.eval_lift, Form.eval, Term.eval]
  let a := digit (s.eval ρ) (U.eval ρ) 0
  let t := digit (s.eval ρ) (U.eval ρ) (H.eval ρ)
  let b := digit (s.eval ρ) (V.eval ρ) 0
  have law := witnesses_eval (push t (push a ρ)) H.lift.lift s.lift.lift M.lift.lift
    (var 1) U.lift.lift V.lift.lift
    (by simpa only [Term.eval_lift] using hs) (by simpa only [Term.eval_lift] using hm)
    (by simp only [Term.eval_lift]; rfl)
  simp only [Term.eval_lift] at law
  change (_ ∧ _ ∧ ∃ i j, a = i ∧ t = j ∧ (∃ k, b = k ∧ j < k) ∧
    (witnessesF H.lift.lift s.lift.lift M.lift.lift (var 1)
      U.lift.lift V.lift.lift).eval (push j (push i ρ))) ↔ _
  constructor
  · rintro ⟨src,dst,i,j,rfl,rfl,⟨k,rfl,lt⟩,w⟩
    exact ⟨src,dst,lt,law.mp w⟩
  · intro e
    exact ⟨e.src,e.dst,a,t,rfl,rfl,⟨b,rfl,e.sep⟩,law.mpr e.atPos⟩

/-- A block is a single base-s column. -/
def block (s H X : Nat) (i : Nat) : Col :=
  digit s (digit (s^(H+1)) X i)

def pathSteps (s H M X : Term n) : Form n :=
  below (num 144) (Supply.adjacent (Supply.radix s.lift H.lift) X.lift (var 0)
    (stepF H.lift.lift.lift s.lift.lift.lift M.lift.lift.lift (var 1) (var 0)))

theorem pathSteps_eval (ρ : Env n) (s H M X : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    let S := block (s.eval ρ) (H.eval ρ) (X.eval ρ)
    (pathSteps s H M X).eval ρ ↔ ∀ i, i < 144 → Edge (s.eval ρ) (H.eval ρ) (S i) (S (i+1)) := by
  dsimp only
  rw [pathSteps, below_eval]
  apply forall_congr'
  intro i
  apply imp_congr Iff.rfl
  have hp : 0 < (Supply.radix s.lift H.lift).eval (push i ρ) := by
    simp only [Supply.radix,Term.eval,Term.eval_lift]
    exact Nat.pow_pos hs
  rw [adj_eval _ _ _ _ _ hp]
  let c := digit (s.eval ρ^(H.eval ρ+1)) (X.eval ρ)
  have k := step_eval (push (c (i+1)) (push (c i) (push i ρ)))
    H.lift.lift.lift s.lift.lift.lift M.lift.lift.lift (var 1) (var 0)
    (by simpa only [Term.eval_lift] using hs) (by simpa only [Term.eval_lift] using hm)
  simp only [Supply.radix,Term.eval,Term.eval_lift,Laver.Arith.next]
  simp only [Term.eval_lift] at k
  exact k

def digitLessF (s A i U j : Term n) : Form n :=
  .ex (.ex (.and (readF s.lift.lift A.lift.lift i.lift.lift (var 1))
    (.and (readF s.lift.lift U.lift.lift j.lift.lift (var 0)) (.lt (var 1) (var 0)))))

theorem digitLess_eval (ρ : Env n) (s A i U j : Term n) (hs : 0 < s.eval ρ) :
    (digitLessF s A i U j).eval ρ ↔
      digit (s.eval ρ) (A.eval ρ) (i.eval ρ) < digit (s.eval ρ) (U.eval ρ) (j.eval ρ) := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption))
    only [digitLessF, Form.eval_ex, Form.eval_and, read_eval, Term.eval_lift, Form.eval, Term.eval]
  change (∃ a b, digit (s.eval ρ) (A.eval ρ) (i.eval ρ) = a ∧
    digit (s.eval ρ) (U.eval ρ) (j.eval ρ) = b ∧ a < b) ↔ _
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩; exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

/-- The scoped formula R uses slot zero for the extracted digit. -/
def withDigit (s X i : Term n) (R : Form (n+1)) : Form n :=
  .ex (.and (readF s.lift X.lift i.lift (var 0)) R)

theorem withDigit_eval (ρ : Env n) (s X i : Term n) (R : Form (n+1)) (hs : 0 < s.eval ρ) :
    (withDigit s X i R).eval ρ ↔ R.eval (push (digit (s.eval ρ) (X.eval ρ) (i.eval ρ)) ρ) := by
  simp (disch := (simp only [Term.eval_lift] <;> assumption))
    only [withDigit,Form.eval_ex,Form.eval_and,read_eval,Term.eval_lift,Term.eval]
  change (∃ a, digit (s.eval ρ) (X.eval ρ) (i.eval ρ) = a ∧ R.eval (push a ρ)) ↔ _
  exact ⟨by rintro ⟨_,rfl,h⟩; exact h, fun h => ⟨_,rfl,h⟩⟩

def pathF (s H M C U X : Term n) : Form n :=
  .and (withDigit (Supply.radix s H) X (num 0) (stepF H.lift s.lift M.lift C.lift (var 0)))
    (.and (pathSteps s H M X)
      (withDigit (Supply.radix s H) X (num 144)
        (digitLessF s.lift (var 0) H.lift U.lift (num 2))))

theorem path_eval (ρ : Env n) (s H M C U X : Term n)
    (hs : 0 < s.eval ρ) (hm : Certificate.Valid (2^s.eval ρ) (M.eval ρ)) :
    let S := block (s.eval ρ) (H.eval ρ) (X.eval ρ)
    (pathF s H M C U X).eval ρ ↔
      Edge (s.eval ρ) (H.eval ρ) (digit (s.eval ρ) (C.eval ρ)) (S 0) ∧
      (∀ i, i < 144 → Edge (s.eval ρ) (H.eval ρ) (S i) (S (i+1))) ∧
      S 144 (H.eval ρ) < digit (s.eval ρ) (U.eval ρ) 2 := by
  have hp : 0 < (Supply.radix s H).eval ρ := Nat.pow_pos hs
  dsimp only
  have steps := pathSteps_eval ρ s H M X hs hm
  dsimp only at steps
  rw [pathF,Form.eval_and,Form.eval_and,withDigit_eval _ _ _ _ _ hp,
    steps,withDigit_eval _ _ _ _ _ hp]
  simp (disch := (simp only [Term.eval_lift] <;> assumption))
    only [step_eval,digitLess_eval,Term.eval_lift,Term.eval,Supply.radix,Laver.Arith.next] <;> rfl

end LTF.E.Coded
