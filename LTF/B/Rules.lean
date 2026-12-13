import LTF.B.HornPA
import LTF.B.HornEval
import LTF.B.Terms

/-!
# Inference rules on proof records

The final field is supplied explicitly. The MP premise has to match
an implication with exactly the required antecedent and consequent.
The proof tape and its two redundant fields are carried in separate
variables, so the arithmetic terms can compute the spliced record.
-/
namespace LTF.B.Internal
open Laver.Arith

variable {n m : Nat}

def verified (p : RecT n) (a : Term n) : Term n :=
  nodeT 0 [p.tape, p.span, p.len, a]

@[simp] theorem sub_verified (σ : Laver.Arith.Sub n m) (p : RecT n) (a : Term n) :
    (verified p a).sub σ = verified (p.sub σ) (a.sub σ) := rfl

@[simp] theorem eval_verified (ρ : Env n) (p : RecT n) (a : Term n) :
    (verified p a).eval ρ = fields (p.tape.eval ρ) (p.span.eval ρ) (p.len.eval ρ)
      (a.eval ρ) := by
  rw [verified, eval_nodeT]
  rfl

theorem verified_out (p : RecT n) : verified p p.out = p.packed := rfl

/-- Eight variables in order: two triples of tape, multiplier and length,
then the antecedent and consequent formula codes. -/
def modus : Clause :=
  let a : Term 8 := .var 6
  let b : Term 8 := .var 7
  let imp := nodeT 3 [a,b]
  let p : RecT 8 := ⟨.var 0, .var 1, .var 2, imp⟩
  let q : RecT 8 := ⟨.var 3, .var 4, .var 5, a⟩
  ⟨8, verified p imp, verified q a, verified (mpT p q a b) b⟩

/-- The set-variable number x is fixed in this clause. -/
def «generalize» (x : Nat) : Clause :=
  let a : Term 4 := .var 3
  let p : RecT 4 := ⟨.var 0, .var 1, .var 2, a⟩
  ⟨4, verified p a, .num 0, verified (genT x a p) (nodeT 4 [.num x, a])⟩

private def mpArgs (p q : RecT n) (a b : Term n) : Vec 8 n
  | 0 => p.tape
  | 1 => p.span
  | 2 => p.len
  | 3 => q.tape
  | 4 => q.span
  | 5 => q.len
  | 6 => a
  | _ => b

private def genArgs (p : RecT n) (a : Term n) : Vec 4 n
  | 0 => p.tape
  | 1 => p.span
  | 2 => p.len
  | _ => a

section Soundness
variable {t : Theory} {P : Nat → Prop}

private theorem sound_mp
    (h : ∀ d w l a, P (fields d w l a) ↔ recordOk t (fields d w l a) = true)
    (ρ : Env 8) (hp : P (modus.lhs.eval ρ)) (hq : P (modus.rhs.eval ρ)) :
    P (modus.head.eval ρ) := by
  change P (fields (ρ 0) (ρ 1) (ρ 2) (node 3 [ρ 6, ρ 7])) at hp
  change P (fields (ρ 3) (ρ 4) (ρ 5) (ρ 6)) at hq
  rw [h] at hp hq
  change P (mpRecord (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7))
  exact (h _ _ _ _).mpr (recordOk_mp hp hq)

private theorem sound_gen
    (h : ∀ d w l a, P (fields d w l a) ↔ recordOk t (fields d w l a) = true)
    (x : Nat) (ρ : Env 4)
    (hp : P ((«generalize» x).lhs.eval ρ)) :
    P ((«generalize» x).head.eval ρ) := by
  change P (fields (ρ 0) (ρ 1) (ρ 2) (ρ 3)) at hp
  rw [h] at hp
  change P (genRecord (ρ 0) (ρ 1) (ρ 2) x (ρ 3))
  exact (h _ _ _ _).mpr (recordOk_gen hp x)

theorem modus_sound
    (h : ∀ d w l a, P (fields d w l a) ↔ recordOk t (fields d w l a) = true) :
    Horn.Sound P modus :=
  fun ρ hp hq => sound_mp h ρ hp hq

theorem generalize_sound
    (h : ∀ d w l a, P (fields d w l a) ↔ recordOk t (fields d w l a) = true)
    (x : Nat) : Horn.Sound P («generalize» x) :=
  fun ρ hp _ => sound_gen h x ρ hp

end Soundness

section Derivation
variable {cs : List Clause} {Γ : Context n}

/-- The substitution fills all eight variables. Its output computes the
relative line reference by skipping the second tape's length. -/
theorem mp_rule (h : modus ∈ cs) (p q : RecT n) (a b : Term n)
    (hp : Proof Γ (Horn.prov cs (verified p (nodeT 3 [a,b]))))
    (hq : Proof Γ (Horn.prov cs (verified q a))) :
    Proof Γ (Horn.prov cs (verified (mpT p q a b) b)) :=
  Horn.fire h (mpArgs p q a b) hp hq

theorem gen_rule {x : Nat} (h : «generalize» x ∈ cs) (p : RecT n) (a : Term n)
    (hp : Proof Γ (Horn.prov cs (verified p a))) :
    Proof Γ (Horn.prov cs (verified (genT x a p) (nodeT 4 [.num x,a]))) :=
  Horn.fire h (genArgs p a) hp (Horn.zero cs)

end Derivation
end LTF.B.Internal
