import LTF.B.Compile
import LTF.B.Concrete

/-!
# A fixed arithmetic circuit iterated once for each successor

At time k the two numeral slots store codes at k, whereas the six proof
slots describe the registers at k+1. The offset allows the compiler to
produce a numeral at *any* requested variable using a single successor
of one of the two stored formulas. The counter at slot 0 supplies the
actual scheme annotation. The zero input has a separate closed record.
-/
namespace LTF.B.Internal.Circuit
open Laver.Arith

def vec9 {α : Type} (a b c d e f g h i : α) : Fin 9 → α := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | 7 => h
  | _ => i

theorem pull_vec9 {n : Nat} (ρ : Env n) (a b c d e f g h i : Term n) :
    Sub.pull (vec9 a b c d e f g h i) ρ =
    vec9 (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (e.eval ρ)
      (f.eval ρ) (g.eval ρ) (h.eval ρ) (i.eval ρ) := by
  funext j
  simp only [Sub.pull, vec9]
  split <;> rfl

def state (k : Nat) : Env 9 :=
  let r := registers (k+1)
  vec9 k (nm k 0).code (nm k 1).code
    (tapeCode r.even) (width r.even) r.even.length
    (tapeCode r.odd) (width r.odd) r.odd.length

def initial : Env 9 := state 0

def prev (v : Nat) : Term 9 := if v = 0 then .var 1 else .var 2

def num (v : Nat) : Term 9 :=
  packT (1-v) (prev (1-v)) (.num (succAt (1-v) v).code)

def old (v : Nat) : RecT 9 :=
  let t := nodeT 3 [num v, .num (X.natFm v).code]
  if v = 0 then ⟨.var 3, .var 4, .var 5, t⟩ else ⟨.var 6, .var 7, .var 8, t⟩

def regs : Registers 9 := ⟨num, old⟩

theorem prev_eval (k v : Nat) (h : v ≤ 1) :
    (prev v).eval (state k) = (nm k v).code := by
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem num_eval (k v : Nat) : (num v).eval (state k) = (nm (k+1) v).code := by
  rw [num, eval_packT, prev_eval k (1-v) (by omega), nm, pack_code]
  rfl

theorem old_codes (k v : Nat) (h : v ≤ 1) :
    (old v).Codes (state k) ((registers (k+1)).get v)
      (.imp (nm (k+1) v) (X.natFm v)) := by
  have out : (nodeT 3 [num v, .num (X.natFm v).code]).eval (state k) =
      (Fm.imp (nm (k+1) v) (X.natFm v)).code := by
    rw [eval_nodeT, List.map_cons, num_eval]
    rfl
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl|rfl <;> exact ⟨rfl, rfl, rfl, out⟩

theorem regs_codes (k : Nat) : regs.Codes (state k) true (k+1) (registers (k+1)) :=
  ⟨num_eval k, fun _ => old_codes k⟩

def next (v : Nat) (h : v ≤ 1) : RecT 9 :=
  emit regs (stepBlock v h).plan

theorem next_codes (k v : Nat) (h : v ≤ 1) :
    (next v h).Codes (state k) ((registers (k+1+1)).get v)
      (.imp (nm (k+1+1) v) (X.natFm v)) := by
  have a := emit_codes (stepBlock v h).typed (regs_codes k)
  rw [X.eval, X.eval_nxt, X.eval_nat] at a
  rw [reg_get_succ (k+1) v h]
  exact a

def step : Sub 9 9 :=
  let u := next 0 (by decide)
  let v := next 1 (by decide)
  vec9 (.add (.var 0) (.num 1)) (num 0) (num 1)
    u.tape u.span u.len v.tape v.span v.len

theorem eval_step (k : Nat) : step.pull (state k) = state (k+1) := by
  have e := next_codes k 0 (by decide)
  have o := next_codes k 1 (by decide)
  simp only [step, pull_vec9, num_eval, e.1, e.2.1, e.2.2.1, o.1, o.2.1, o.2.2.1]
  rfl

def run : Nat → Env 9
  | 0 => initial
  | k+1 => step.pull (run k)

theorem run_eq (k : Nat) : run k = state k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih, eval_step]

section Generic
variable {e s : Unary}

def reduceT (c : CInput e s) : RecT 9 := emit regs (endBlock c).plan

def schemeT (e : Unary) : RecT 9 :=
  singleT (nodeT 8 [.add (.add (.var 0) (.num 1)) (.num 2)]) (expr regs (X.two e))

def finalT (c : CInput e s) : RecT 9 :=
  mpT (reduceT c) (schemeT e) (expr regs (X.two e)) (expr regs (X.goal s))

theorem reduce_codes (c : CInput e s) (k : Nat) :
    (reduceT c).Codes (state k) (reduction c (k+1))
      (.imp (instanceAt e (k+1+2)) (instanceAt s (k+1))) := by
  have h := emit_codes (endBlock c).typed (regs_codes k)
  rw [X.eval, X.eval_two, X.eval_goal] at h
  exact h

theorem scheme_codes (e : Unary) (k : Nat) :
    (schemeT e).Codes (state k) (onlyAxiom e (k+1)) (instanceAt e (k+1+2)) := by
  apply codes_singleT (O := .scheme (k+1+2))
  · rw [eval_nodeT]
    rfl
  · rw [expr_eval (regs_codes k), X.eval_two]

theorem final_codes (c : CInput e s) (k : Nat) :
    (finalT c).Codes (state k) (generate c (k+1)) (instanceAt s (k+1)) := by
  apply codes_mpT (reduce_codes c k) (scheme_codes e k)
  · rw [expr_eval (regs_codes k), X.eval_two]
  · rw [expr_eval (regs_codes k), X.eval_goal]

end Generic

def output (c : UpperInput) : RecT 9 := finalT c

theorem output_codes (c : UpperInput) (k : Nat) :
    (output c).Codes (state k) (generate c (k+1)) (instanceAt sigmaHat (k+1)) :=
  final_codes c k

theorem eval_output (c : UpperInput) (k : Nat) :
    (output c).tape.eval (state k) = d c (k+1) := (output_codes c k).1

theorem eval_out (c : UpperInput) (k : Nat) :
    (output c).out.eval (state k) = sigmaCode (k+1) := (output_codes c k).2.2.2

def zero (c : UpperInput) : RecT 0 :=
  .lit (generate c 0) (instanceAt sigmaHat 0)

theorem zero_codes (c : UpperInput) :
    (zero c).Codes empty (generate c 0) (instanceAt sigmaHat 0) :=
  RecT.codes_lit _ _ _

theorem eval_zero (c : UpperInput) :
    (zero c).tape.eval empty = d c 0 := (zero_codes c).1

theorem eval_zero_out (c : UpperInput) :
    (zero c).out.eval empty = sigmaCode 0 := (zero_codes c).2.2.2

def proofAt (c : UpperInput) : Nat → Nat
  | 0 => (zero c).tape.eval empty
  | k+1 => (output c).tape.eval (run k)

theorem proofAt_eq (c : UpperInput) (k : Nat) : proofAt c k = d c k := by
  cases k with
  | zero => exact eval_zero c
  | succ k => rw [proofAt, run_eq, eval_output]

theorem checked (c : UpperInput) (k : Nat) :
    Prf_TE (proofAt c k) (sigmaCode k) = true := by
  rw [proofAt_eq]
  exact generator_nat c k

end LTF.B.Internal.Circuit
