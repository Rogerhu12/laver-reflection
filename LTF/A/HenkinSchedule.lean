import LTF.A.Outer
import LTF.A.Lists

/-!
# Scheduling universal questions

At stage k there are exactly k parameter slots. A question already formulated
with n parameters is shifted to stage k, leaving the innermost (quantified)
slot fixed. An injective numerical key exceeding n permits a single query
per stage. This is an external construction and requires no effectiveness
of the consistency decisions.
-/

namespace LTF.A.Model.Henkin
open Laver.Arith (Term Form Context raiseCtx Proof PA)
open LTF.A.Outer (ids compose form_id form_comp term_shift up_comp wk)
abbrev Map := Laver.Arith.Sub
variable {n m k : Nat}

private def tc : Term n → Nat
  | .var i => Code.cons 0 i.val
  | .num v => Code.cons 1 v
  | .add a b => Code.cons 2 (Code.cons (tc a) (tc b))
  | .mul a b => Code.cons 3 (Code.cons (tc a) (tc b))
  | .pow a b => Code.cons 4 (Code.cons (tc a) (tc b))

private theorem tc_inj {a b : Term n} (h : tc a = tc b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp only [tc, Code.cons_inj] at h <;>
    obtain ⟨ht,h⟩ := h <;> cases ht
  · exact congrArg Term.var (Fin.ext h)
  · exact congrArg Term.num h
  all_goals
    rename_i ih jh _ _
    rw [ih h.1, jh h.2]

private def fc {n : Nat} : Form n → Nat
  | .eq a b => Code.cons 0 (Code.cons (tc a) (tc b))
  | .lt a b => Code.cons 1 (Code.cons (tc a) (tc b))
  | .neg p => Code.cons 2 (fc p)
  | .imp p q => Code.cons 3 (Code.cons (fc p) (fc q))
  | .all p => Code.cons 4 (fc p)

private theorem fc_inj {p q : Form n} (h : fc p = fc q) : p = q := by
  induction p <;> cases q <;>
    simp only [fc, Code.cons_inj] at h <;>
    obtain ⟨ht,h⟩ := h <;> cases ht
  · rw [tc_inj h.1,tc_inj h.2]
  · rw [tc_inj h.1,tc_inj h.2]
  · rename_i ih _
    rw [ih h]
  · rename_i ih jh _ _
    rw [ih h.1,jh h.2]
  · rename_i ih _
    rw [ih h]

private abbrev Task := Σ n : Nat, Form (n+1)
private def key (t : Task) := Code.cons t.1 (fc t.2)

private theorem key_inj {a b : Task} (h : key a = key b) : a = b := by
  obtain ⟨n,p⟩ := a
  obtain ⟨m,q⟩ := b
  change Code.cons n (fc p) = Code.cons m (fc q) at h
  obtain ⟨rfl,h⟩ := Code.cons_inj.mp h
  rw [fc_inj h]

def shiftTo (n k : Nat) : Map n k :=
  fun i => if h : n ≤ k then .var ⟨i.val + (k-n), by omega⟩ else .num 0

theorem shiftTo_id (n : Nat) : shiftTo n n = ids := by
  funext i
  simp [shiftTo,ids]

theorem shiftTo_step (h : n ≤ k) :
    shiftTo n (k+1) = compose (.shift k) (shiftTo n k) := by
  funext i
  simp only [shiftTo, dite_eq_left h, dite_eq_left (Nat.le_succ_of_le h),
    compose,Term.sub,Laver.Arith.Sub.shift]
  congr 1
  exact Fin.ext (by simp; omega)

open Classical in
noncomputable def task (k : Nat) : Form (k+1) :=
  if h : ∃ q : Task, key q = k then
    let q := Classical.choose h
    q.2.sub (shiftTo q.1 k).up
  else .eq (.num 0) (.num 0)

theorem scheduled (p : Form (n+1)) :
    ∃ k, n ≤ k ∧ task k = p.sub (shiftTo n k).up := by
  let q : Task := ⟨n,p⟩
  let k := key q
  have e : ∃ r : Task, key r = k := ⟨q,rfl⟩
  refine ⟨k, Nat.le_of_lt (Code.fst_lt_cons n (fc p)), ?_⟩
  have he : Classical.choose e = q := key_inj (Classical.choose_spec e)
  rw [task, dite_eq_left e]
  dsimp only
  rw [he]

def bad : Form n := .neg (.eq (.num 0) (.num 0))

def Cons (Γ : Context n) : Prop := ¬ Proof Γ bad

/- A negative answer is recorded immediately at the new slot. -/
open Classical in
noncomputable def step (Γ : Context n) : Context (n+1) :=
  if Proof Γ (.all (task n)) then raiseCtx Γ else .neg (task n) :: raiseCtx Γ

theorem keep {Γ : Context n} {p : Form n} (hp : Proof Γ p) :
    Proof (step Γ) p.lift := by
  unfold step
  split
  · exact wk hp
  · exact (wk hp).more _

theorem witness {Γ : Context n} (h : ¬ Proof Γ (.all (task n))) :
    Proof (step Γ) (.neg (task n)) := by
  rw [step, ite_eq_right h]
  exact .here _ _

theorem step_cons {Γ : Context n} (h : Cons Γ) : Cons (step Γ) := by
  unfold Cons step
  split
  · intro f
    exact h ((Proof.gen f).spec (.num 0))
  · rename_i hn
    intro f
    exact hn (.gen (.reductio (.refl (.num 0)) f))

/-- The chain starts with the negation of an unprovable sentence. -/
noncomputable def chain (p : Form 0) : (n : Nat) → Context n
  | 0 => [p.neg]
  | k+1 => step (chain p k)

theorem chain_cons {p : Form 0} (h : ¬ PA p) (n : Nat) : Cons (chain p n) := by
  induction n with
  | zero => exact fun f => h (.reductio (.refl (.num 0)) f)
  | succ _ ih => exact step_cons ih

end LTF.A.Model.Henkin
