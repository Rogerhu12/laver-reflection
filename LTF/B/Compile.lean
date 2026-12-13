import LTF.B.Terms

/-!
# Compilation of finite proof plans to terms of arithmetic

The input contains numeral formula codes and the previous proof records.
Each output field is a term built solely from arithmetic syntax. Substitution
acts on the input terms without inspecting their numerical values.
-/
namespace LTF.B.Internal
open Laver.Arith

structure Registers (n : Nat) where
  num : Nat → Term n
  old : Nat → RecT n

variable {n m : Nat}

def Registers.sub (σ : Laver.Arith.Sub n m) (r : Registers n) : Registers m :=
  ⟨fun v => (r.num v).sub σ, fun v => (r.old v).sub σ⟩

/-- This representation assertion does not assume correctness of either proof.
The latter is the independent invariant Inv. -/
structure Registers.Codes (ρ : Env n) (r : Registers n) (use : Bool)
    (k : Nat) (g : Reg) : Prop where
  num : ∀ v, (r.num v).eval ρ = (nm k v).code
  old : use = true → ∀ v, v ≤ 1 →
    (r.old v).Codes ρ (g.get v) (.imp (nm k v) (X.natFm v))

def expr (r : Registers n) : X → Term n
  | .lit a => .num a.code
  | .num v => r.num v
  | .neg a => nodeT 2 [expr r a]
  | .imp a b => nodeT 3 [expr r a, expr r b]
  | .all x a => nodeT 4 [.num x, expr r a]

open X

/-- The constant constructor reads the conclusion from the head of its tape.
The default is unreachable on a typed constant. -/
def emit (r : Registers n) : Plan → RecT n
  | .const p => RecT.lit p ((refAt p 0).getD (.eq 0 0))
  | .old v => r.old v
  | .selfInst x a => singleT (nodeT 3 [.num x, .num x, expr r a])
      (expr r (imp (all x a) a))
  | .k a b => singleT (nodeT 0 [expr r a, expr r b])
      (expr r (imp a (imp b a)))
  | .s a b c => singleT (nodeT 1 [expr r a, expr r b, expr r c])
      (expr r (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
  | .c a b => singleT (nodeT 2 [expr r a, expr r b])
      (expr r (imp (imp (neg b) (neg a)) (imp a b)))
  | .dist x a b => singleT (nodeT 4 [.num x, expr r a, expr r b])
      (expr r (imp (all x (imp a b)) (imp a (all x b))))
  | .mp a b p q => mpT (emit r p) (emit r q) (expr r a) (expr r b)
  | .gen x a p => genT x (expr r a) (emit r p)

section Substitution
variable (σ : Laver.Arith.Sub n m) (r : Registers n)

@[simp] theorem expr_sub (a : X) :
    (expr r a).sub σ = expr (r.sub σ) a := by
  induction a with
  | lit | num => rfl
  | _ => simp only [expr, sub_nodeT, List.map_cons, List.map_nil, Term.sub, *]

@[simp] theorem emit_sub (p : Plan) :
    (emit r p).sub σ = emit (r.sub σ) p := by
  induction p with
  | const | old => rfl
  | _ => simp only [emit, sub_singleT, sub_mpT, sub_genT, sub_nodeT, List.map_cons,
      List.map_nil, Term.sub, expr_sub, *]

@[simp] theorem Registers.codes_sub (ρ : Env m) (use : Bool) (k : Nat) (g : Reg) :
    (r.sub σ).Codes ρ use k g ↔ r.Codes (σ.pull ρ) use k g := by
  constructor <;> intro h
  · exact ⟨fun v => (Term.eval_sub σ ρ (r.num v)).symm.trans (h.num v),
      fun hu v hv => (RecT.codes_sub σ ρ (r.old v) _ _).mp (h.old hu v hv)⟩
  · exact ⟨fun v => (Term.eval_sub σ ρ (r.num v)).trans (h.num v),
      fun hu v hv => (RecT.codes_sub σ ρ (r.old v) _ _).mpr (h.old hu v hv)⟩

end Substitution

variable {ρ : Env n} {r : Registers n} {use : Bool} {k : Nat} {g : Reg} {p : Plan} {a : X}

theorem expr_eval (hr : r.Codes ρ use k g) (a : X) :
    (expr r a).eval ρ = (a.eval k).code := by
  induction a with
  | lit => rfl
  | num v => exact hr.num v
  | _ => simp only [expr, eval_nodeT, List.map_cons, List.map_nil, Term.eval,
      X.eval, Fm.code, *]

theorem emit_codes (h : Typed use p a) (hr : r.Codes ρ use k g) :
    (emit r p).Codes ρ (p.run k g) (a.eval k) := by
  induction h with
  | const hc fixed =>
    rw [emit, Plan.run, (check_iff.mp hc).2, frozen fixed k]
    exact RecT.codes_lit ρ _ _
  | old v hv hu => exact hr.old hu v hv
  | mp _ _ ih jh => exact codes_mpT ih jh (expr_eval hr _) (expr_eval hr _)
  | gen x _ ih => exact codes_genT x ih (expr_eval hr _)
  | _ =>
    rw [emit, Plan.run]
    refine codes_singleT ?_ (expr_eval hr _)
    simp only [eval_nodeT, List.map_cons, List.map_nil, Term.eval, expr_eval hr, Origin.code]

theorem emit_checked (h : Typed use p a) (hr : r.Codes ρ use k g)
    (hi : use = true → Inv k g) : recordOk .zf ((emit r p).eval ρ) = true :=
  ((emit_codes h hr).checked .zf).trans (h.correct k g hi)

end LTF.B.Internal
