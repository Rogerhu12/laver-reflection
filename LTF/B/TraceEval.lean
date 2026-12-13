import LTF.B.Trace
namespace LTF.B.Internal

open Laver.Arith
variable {w n : Nat}

/-- Block extension. Coordinates agree with the de Bruijn order of slots. -/
def pushV (ρ : Env n) : (k : Nat) → Env k → Env (n+k)
  | 0, _ => ρ
  | k+1, v => push (v 0) (pushV ρ k fun j => v j.succ)

theorem pushV_cons (ρ : Env n) (v : Env w) (a : Nat) :
    pushV ρ (w+1) (push a v) = push a (pushV ρ w v) := by
  simp [pushV, push]

theorem eval_bind_ex (ρ : Env n) (p : Form (n+w)) :
    (bind true n w p).eval ρ ↔ ∃ v : Env w, p.eval (pushV ρ w v) := by
  induction w with
  | zero =>
    rw [bind]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    rw [bind, ih]
    simp only [↓reduceIte, Form.eval_ex]
    constructor
    · rintro ⟨v,a,h⟩
      exact ⟨push a v, by rw [pushV_cons]; exact h⟩
    · rintro ⟨v,h⟩
      exact ⟨fun j => v j.succ, v 0, h⟩

theorem eval_bind_all (ρ : Env n) (p : Form (n+w)) :
    (bind false n w p).eval ρ ↔ ∀ v : Env w, p.eval (pushV ρ w v) := by
  induction w with
  | zero =>
    rw [bind]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [bind, ih]
    simp only [Bool.false_eq_true, ↓reduceIte, Form.eval]
    constructor
    · intro h v
      exact h (fun j => v j.succ) (v 0)
    · intro h v a
      simpa only [pushV_cons] using h (push a v)

theorem eval_upN (ρ : Env n) (v : Env w) (t : Term n) :
    (upN w t).eval (pushV ρ w v) = t.eval ρ := by
  induction w with
  | zero => rfl
  | succ k ih => rw [upN,pushV,Term.eval_lift,ih]

theorem eval_slots (ρ : Env n) (v : Env w) :
    Sub.pull (slots n w) (pushV ρ w v) = v := by
  induction w with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simp only [Sub.pull, slots, extend, Fin.cases_succ, bump, pushV, Term.eval_lift]
      exact congrFun (ih (fun i => v i.succ)) i

theorem eval_join (ρ : Env n) (v : Env w) :
    (join (ids n) w (fun j => Term.num (v j))).pull ρ = pushV ρ w v := by
  induction w with
  | zero => rfl
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simp only [Sub.pull, join, extend, Fin.cases_succ, pushV]
      have h := congrFun (ih (fun i => v i.succ)) i
      simpa [push, Sub.pull] using h

theorem Rel.someV_eval (P : Rel w) (ρ : Env n) (x : Term n) :
    (P.someV x).eval ρ ↔ ∃ v : Env w, (P.atV x (fun j => Term.num (v j))).eval ρ := by
  rw [Rel.someV, eval_bind_ex]
  apply exists_congr
  intro v
  have h := Form.eval_sub (join (ids n) w (fun j => Term.num (v j))) ρ
    (P.atV (upN w x) (slots n w))
  rw [P.subst, upper_join, slot_join, tId, eval_join] at h
  exact h.symm

/-- A finite family of positions, with repetitions allowed, encoded by
the bits of a single natural number. -/
def encodeBits : List Nat → Nat
  | [] => 0
  | i :: xs => 2^i ||| encodeBits xs

theorem encodeBits_spec (xs : List Nat) (i : Nat) :
    (encodeBits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encodeBits]
  | cons j ys ih =>
    rw [encodeBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih,
      List.mem_cons, eq_comm (a := j)]

theorem testBit_iff_pair (s i : Nat) :
    s.testBit i = true ↔ ∃ q r : Nat, r < 2^i ∧ s = cons i q + r := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  constructor
  · intro ho
    refine ⟨s / 2^i / 2, s % 2^i, Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    have h : 2 * (s / 2^i / 2) + 1 = s / 2^i := by omega
    rw [cons, h, Nat.div_add_mod]
  · rintro ⟨q,r,hr,rfl⟩
    rw [cons, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr]
    omega


theorem bit_eval (ρ : Env n) (s i : Term n) :
    (bit s i).eval ρ ↔ (s.eval ρ).testBit (i.eval ρ) = true := by
  simp only [bit, Form.eval_ex, Form.eval_and, Form.eval, Term.eval, Term.eval_lift, eval_pairT]
  exact (testBit_iff_pair _ _).symm

theorem le_eval (ρ : Env n) (x y : Term n) :
    (Order.le x y).eval ρ ↔ x.eval ρ ≤ y.eval ρ := by
  simp only [Order.le, Form.eval_ex, Form.eval, Term.eval_lift, Term.eval]
  change (∃ d : Nat, y.eval ρ = x.eval ρ + d) ↔ _
  constructor
  · rintro ⟨d,h⟩
    omega
  · intro h
    exact ⟨y.eval ρ - x.eval ρ, by omega⟩

namespace Trace

def position (i : Nat) (v : Env w) : Nat := cons i (encList id (List.ofFn v))

theorem position_inj {i j : Nat} {v u : Env w} :
    position i v = position j u ↔ i = j ∧ v = u := by
  rw [position, position, cons_inj]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have g := congrArg (decList (α := Nat) some) h
    have dec (xs : List Nat) : decList some (encList id xs) = some xs :=
      decList_encList (fun _ => rfl) xs
    rw [dec,dec] at g
    have he := Option.some.inj g
    funext a
    have e : (List.ofFn v)[a.val]? = (List.ofFn u)[a.val]? := congrArg (·[a.val]?) he
    simpa [List.getElem?_eq_getElem, a.isLt] using e
  · rintro rfl
    rfl

def Marked (s i : Nat) (v : Env w) := s.testBit (position i v) = true

def ClosedAt (M : Machine w) (s k : Nat) :=
  Marked s 0 M.initial ∧ ∀ j, j ≤ k → ∀ t : Env w,
    Marked s j t → Marked s (j+1) (M.step.pull t)

/-- Use a finite code for precisely the graph through k+1. This last
successor is included because the rule is active even at index k. -/
def graphBits (M : Machine w) (k : Nat) : Nat :=
  encodeBits ((List.range (k+2)).map fun j => position j (M.run j))

theorem graphBits_spec (M : Machine w) (k i : Nat) (v : Env w) :
    Marked (graphBits M k) i v ↔ i ≤ k+1 ∧ M.run i = v := by
  rw [Marked,graphBits,encodeBits_spec,List.mem_map]
  simp only [List.mem_range,position_inj]
  constructor
  · rintro ⟨j,h,rfl,he⟩
    exact ⟨by omega,he⟩
  · rintro ⟨h,he⟩
    exact ⟨i,by omega,rfl,he⟩

theorem graphBits_closed (M : Machine w) (k : Nat) : ClosedAt M (graphBits M k) k := by
  constructor
  · exact (graphBits_spec ..).mpr ⟨Nat.zero_le _,rfl⟩
  · intro j hj t ht
    obtain ⟨_,rfl⟩ := (graphBits_spec ..).mp ht
    exact (graphBits_spec ..).mpr ⟨Nat.succ_le_succ hj,rfl⟩

theorem closed_iff_run (M : Machine w) (k : Nat) (v : Env w) :
    (∀ s, ClosedAt M s k → Marked s k v) ↔ M.run k = v := by
  constructor
  · intro h
    exact ((graphBits_spec ..).mp (h _ (graphBits_closed M k))).2
  · rintro rfl s hs
    suffices ∀ i, i ≤ k → Marked s i (M.run i) from this k (Nat.le_refl k)
    intro i
    induction i with
    | zero => exact fun _ => hs.1
    | succ i ih =>
      intro h
      have hi : i ≤ k := Nat.le_of_succ_le h
      exact hs.2 i hi (M.run i) (ih hi)

theorem mark_eval (ρ : Env n) (s i : Term n) (v : Vec w n) :
    (mark s i v).eval ρ ↔ Marked (s.eval ρ) (i.eval ρ) (Sub.pull v ρ) := by
  rw [mark, bit_eval, eval_pairT, eval_listT, List.map_ofFn]
  rfl

theorem step_eval (M : Machine w) (ρ : Env n) (v : Vec w n) :
    Sub.pull (step M v) ρ = M.step.pull (Sub.pull v ρ) := by
  funext j
  exact Term.eval_sub v ρ (M.step j)

theorem rule_eval (M : Machine w) (ρ : Env n) (s i : Term n) :
    (rule M s i).eval ρ ↔ ∀ t : Env w,
      Marked (s.eval ρ) (i.eval ρ) t → Marked (s.eval ρ) (i.eval ρ + 1) (M.step.pull t) := by
  simp only [rule, eval_bind_all, fire, Form.eval, mark_eval, step_eval, eval_slots,
    next, Term.eval, eval_upN]

theorem closed_eval (M : Machine w) (ρ : Env n) (s k : Term n) :
    (closed M s k).eval ρ ↔ ClosedAt M (s.eval ρ) (k.eval ρ) := by
  simp only [closed, Form.eval_and, Form.eval, mark_eval, rule_eval, le_eval,
    Term.eval, Term.eval_lift]
  rfl

theorem reach_eval (M : Machine w) (ρ : Env n) (i : Term n) (v : Vec w n) :
    (reach M i v).eval ρ ↔ M.run (i.eval ρ) = fun j => (v j).eval ρ := by
  have eb (s : Nat) : Sub.pull (bump v) (push s ρ) = Sub.pull v ρ :=
    funext fun j => Term.eval_lift ρ s (v j)
  simp only [reach, Form.eval, closed_eval, mark_eval, Term.eval, Term.eval_lift, eb]
  exact closed_iff_run M (i.eval ρ) (Sub.pull v ρ)

end Trace
end LTF.B.Internal
