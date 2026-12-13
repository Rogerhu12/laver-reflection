import LTF.A.Apply
import LTF.A.Length

/-! The only two predicate slots are the arithmetic-to-set translation
graph and the verifier for the numeral-by-numeral extension of pure ZF.
Both are object formulas, with the first argument in slot zero. -/
namespace LTF.A.Outer
open Laver.Arith (Term Form Proof PA Context empty push sigma ltSentence)

structure Backend where
  translate : Form 2
  prfTE : Form 2

variable {n m : Nat} {Γ : Context n}

def shape (b a : Term n) := Form.ex (.and (len a.lift (.var 0)) (formed b.lift (.var 0)))

/-- The existential variables in order are the closed arithmetic code and
its set-theoretic translation. The proof code is still universally bound. -/
def checked (B : Backend) (b a d : Term n) : Form n :=
  .ex (.ex (.and (instanceGraph b.lift.lift a.lift.lift (.var 1))
    (.and (bin B.translate (.var 1) (.var 0)) (bin B.prfTE d.lift.lift (.var 0)))))

def accepted (B : Backend) (b a d : Term n) := Form.and (shape b a) (checked B b a d)

def clause (B : Backend) (b a d : Term n) := Form.imp (accepted B b a d) (truth b a)

def RFN (B : Backend) : Form 0 :=
  .all (.all (.all (clause B (.var 2) (.var 1) (.var 0))))

def goal (B : Backend) : Form 0 := .iff ltSentence (RFN B)

theorem shape_spec (ρ : Env n) (b a : Term n) :
    (shape b a).eval ρ ↔ formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true := by
  simp only [shape, Form.eval_ex, Form.eval_and, len_spec, formed_spec, Term.eval_lift, Term.eval]
  change (∃ l, Code.length (a.eval ρ) = l ∧ formSigma1 (b.eval ρ) l = true) ↔ _
  simp

def denotes (R : Form 2) (x y : Nat) : Prop := R.eval (push x (push y empty))

theorem bin_eval (R : Form 2) (ρ : Env n) (x y : Term n) :
    (bin R x y).eval ρ ↔ denotes R (x.eval ρ) (y.eval ρ) := by
  rw [bin,Form.eval_sub,denotes]
  have e : (two x y).pull ρ = push (x.eval ρ) (push (y.eval ρ) empty) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have h : j = 0 := Fin.ext (by omega)
      subst j
      rfl
  rw [e]

theorem checked_spec (B : Backend) (ρ : Env n) (b a d : Term n) :
    (checked B b a d).eval ρ ↔
      formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true ∧
      ∃ u, denotes B.translate (substCode (b.eval ρ) (a.eval ρ)) u ∧ denotes B.prfTE (d.eval ρ) u := by
  simp only [checked, Form.eval_ex, Form.eval_and, instance_spec, bin_eval, Term.eval_lift, Term.eval]
  change (∃ q u, (formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true ∧
    substCode (b.eval ρ) (a.eval ρ) = q) ∧
    denotes B.translate q u ∧ denotes B.prfTE (d.eval ρ) u) ↔ _
  constructor
  · rintro ⟨_,u,⟨h,rfl⟩,k,hp⟩
    exact ⟨h,u,k,hp⟩
  · rintro ⟨h,u,k,hp⟩
    exact ⟨_,u,⟨h,rfl⟩,k,hp⟩

theorem rfn_spec (B : Backend) :
    (RFN B).eval empty ↔ ∀ b a d,
      formSigma1 b (Code.length a) = true ∧
      (∃ u, denotes B.translate (substCode b a) u ∧ denotes B.prfTE d u) →
      trSigma1 b a := by
  simp only [RFN, clause, accepted, Form.eval, Form.eval_and, shape_spec, checked_spec,
    truth_spec, Term.eval, and_self_left]
  rfl

@[simp] theorem shape_sub (b a : Term n) (s : Args n m) :
    (shape b a).sub s = shape (b.sub s) (a.sub s) := by
  simp only [shape,Form.ex,Form.and,Form.sub,len_sub,formed_sub,lift_sub]
  rfl

@[simp] theorem checked_sub (B : Backend) (b a d : Term n) (s : Args n m) :
    (checked B b a d).sub s = checked B (b.sub s) (a.sub s) (d.sub s) := by
  simp only [checked,Form.ex,Form.and,Form.sub,instance_sub,bin_sub,lift_sub]
  rfl

@[simp] theorem accepted_sub (B : Backend) (b a d : Term n) (s : Args n m) :
    (accepted B b a d).sub s = accepted B (b.sub s) (a.sub s) (d.sub s) := by
  simp only [accepted, Form.and,Form.sub,shape_sub,checked_sub]

@[simp] theorem clause_sub (B : Backend) (b a d : Term n) (s : Args n m) :
    (clause B b a d).sub s = clause B (b.sub s) (a.sub s) (d.sub s) := by
  rw [clause,Form.sub,accepted_sub,truth_sub]
  rfl

def single (k : Term n) := consT k (.num 0)
def fixed : Term n := .num sigmaBlock.code

/-- No hypothesis about the syntax or length of the selected instance. -/
theorem shape_one (p : Block 1) (k : Term n) :
    Proof Γ (shape (.num p.code) (single k)) := by
  apply Proof.exI (.num 1)
  simp only [Form.inst,Form.and,Form.sub,len_sub,formed_sub,lift_plug]
  exact .pair (len_singleton k) (form_code 1 p)

theorem shape_sigma : PA (.all (shape fixed (single (.var 0)))) :=
  .gen (shape_one sigmaBlock _)

/-- B's uniform PA proof, with the actual instance graph. An extra graph
for the generating function may be conjoined before forgetting it. -/
def Generated (B : Backend) : Form 0 :=
  .all (.ex (checked B fixed (single (.var 1)) (.var 0)))

def TruthEquation : Form 0 := .all (.iff (truth fixed (single (.var 0))) sigma)

private theorem equation_of (i : Nat)
    (h : ∀ k, trSigma1 i (Code.cons k 0) ↔ sigma.eval (push k empty)) :
    (Form.all (.iff (truth (.num i) (single (.var 0))) sigma)).eval empty := by
  rw [Form.eval]
  intro k
  rw [Form.iff,Form.eval_and,Form.eval, Form.eval,truth_spec,single,consT_eval]
  exact ⟨(h k).mp,(h k).mpr⟩

theorem equation_standard : TruthEquation.eval empty :=
  equation_of sigmaBlock.code trSigma1_sigmaBlock

theorem closed3 (p : Form 0) (s : Args 3 2) :
    p.lift.lift.lift.sub s = p.lift.lift := by
  simp only [Form.lift,form_comp]
  congr 1
  funext i
  exact Fin.elim0 i

theorem specialize (B : Backend) (b a d : Term 2) :
    Proof [(RFN B).lift.lift] (clause B b a d) := by
  have e : Proof [(RFN B).lift.lift.lift] (clause B (.var 2) (.var 1) (.var 0)) :=
    (Proof.here (RFN B) []).fresh.fresh.fresh
  have h := proof_sub e (three d a b)
  rw [List.map_cons,List.map_nil,closed3,clause_sub] at h
  exact h

/-- Discharge the eigenvariable d in PA after selecting the literal
formula code and the open singleton assignment. -/
theorem upper (B : Backend) (gen : PA (Generated B)) (eqn : PA TruthEquation) :
    PA (.imp (RFN B) ltSentence) := by
  apply Proof.intro
  apply Proof.gen
  have g : Proof [(RFN B).lift] (.ex (checked B fixed (single (.var 1)) (.var 0))) :=
    gen.fresh.closed
  apply Proof.exE g
  have rule := specialize B fixed (single (.var 1)) (.var 0)
  have u : Proof [] (.imp (truth fixed (single (.var 0))) sigma) := eqn.fresh.fst
  have v : Proof [] (.imp (truth fixed (single (.var 1))) sigma.lift) := by
    have v := wk u
    rw [Form.lift,Form.sub,truth_sub] at v
    exact v
  exact .mp v.closed (.mp (rule.more _) (.pair (shape_one sigmaBlock _) (.here _ _)))

end LTF.A.Outer
