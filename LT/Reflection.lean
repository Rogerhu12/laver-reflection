import LT.PA
import LT.LTForm

/-!
Object-level logical assembly for (3), (25) and (91). An instance is a single
natural number intended to pack (formula, assignment, derivation). The three
predicates on that number are **parameters**, not a verified arithmetization
of a specific theory. In particular no proof-checker axiom is introduced.
Every input below is a syntactic derivation in the calculus of LT.PA.
-/

namespace Laver.Arith

variable {n : Nat}

theorem Proof.closed {Γ : Context n} {p : Form n} (h : Proof [] p) : Proof Γ p :=
  h.weak (fun _ h => False.elim (List.not_mem_nil h))

theorem Proof.more {Γ : Context n} {p : Form n} (h : Proof Γ p) (q : Form n) :
    Proof (q :: Γ) p := h.weak (fun _ hx => List.mem_cons_of_mem _ hx)

theorem Proof.here (p : Form n) (Γ : Context n) : Proof (p :: Γ) p := .hyp (by simp)

theorem Proof.chain {Γ : Context n} {p q r : Form n}
    (h : Proof Γ (.imp p q)) (k : Proof Γ (.imp q r)) : Proof Γ (.imp p r) :=
  .intro (.mp (k.more p) (.mp (h.more p) (.here _ _)))

/-- Insert an unused slot *after* the first (innermost) binder. -/
def tail (p : Form 1) : Form 2 := p.sub (Sub.shift 0).up

theorem tail_eval (p : Form 1) (x y : Nat) :
    (tail p).eval (push x (push y empty)) ↔ p.eval (push x empty) := by
  rw [tail, Form.eval_sub, Sub.pull_up, Sub.pull_shift]

/-- Shape checks class and assignment length. The proof predicate is intended
to verify a derivation of the translated closed numeral instance. -/
structure Reflection where
  shape : Form 1
  prf : Form 1
  truth : Form 1

namespace Reflection

def accepted (D : Reflection) := Form.and D.shape D.prf

def rfn (D : Reflection) : Form 0 := .all (.imp D.accepted D.truth)

/-- Internal existence of an accepted instance returning the requested goal.
Here x is in the outer slot and the packed witness in the inner slot. -/
def witness (D : Reflection) (goal : Form 1) : Form 2 :=
  .and (tail D.accepted) (.imp (tail D.truth) goal.lift)

def generator (D : Reflection) (goal : Form 1) : Form 0 :=
  .all (.ex (D.witness goal))

theorem rfn_eval (D : Reflection) :
    D.rfn.eval empty ↔ ∀ x, D.shape.eval (push x empty) ∧ D.prf.eval (push x empty) →
      D.truth.eval (push x empty) := by
  simp only [rfn, Form.eval, accepted, Form.eval_and]

theorem generator_eval (D : Reflection) (g : Form 1) :
    (D.generator g).eval empty ↔ ∀ k, ∃ x,
      (D.shape.eval (push x empty) ∧ D.prf.eval (push x empty)) ∧
      (D.truth.eval (push x empty) → g.eval (push k empty)) := by
  simp only [generator, witness, Form.eval, Form.eval_ex, Form.eval_and, tail_eval,
    Form.eval_lift, accepted]

/-- The eigenvariable for the accepted proof is discharged *inside* PA. -/
theorem discharge (D : Reflection) (goal : Form 1) (Γ : Context 1)
    (rf : Proof Γ D.rfn.lift)
    (h : Proof Γ (.ex (D.witness goal))) : Proof Γ goal := by
  have all' : Proof Γ (.all (.imp (tail D.accepted) (tail D.truth))) := rf
  have rule := all'.fresh.more (D.witness goal)
  have w := Proof.here (D.witness goal) (raiseCtx Γ)
  exact .exE h (.mp (.snd w) (.mp rule (.fst w)))

theorem reflect_generated (D : Reflection) (g : Form 1) (h : PA (D.generator g)) :
    PA (.imp D.rfn (.all g)) := by
  apply Proof.intro
  apply Proof.gen
  exact D.discharge g [D.rfn.lift] (.here _ _) ((Proof.fresh h).closed)

/-- Logical last step of §3.5. A standard k-indexed collection of Lean
proofs cannot be substituted for the closed PA derivation required here. -/
theorem upper (D : Reflection) (h : PA (D.generator sigma)) :
    PA (.imp D.rfn ltSentence) := D.reflect_generated sigma h

/-- A proof translation with the witness-number change inside PA. -/
def maps (S T : Reflection) : Form 0 :=
  .all (.imp S.accepted (.ex (T.witness S.truth)))

theorem transfer {S T : Reflection} (h : PA (S.maps T)) :
    PA (.imp T.rfn S.rfn) := by
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  have f : Proof [S.accepted,T.rfn.lift] (.imp S.accepted (.ex (T.witness S.truth))) :=
    (Proof.fresh h).closed
  exact T.discharge S.truth _ ((Proof.here T.rfn.lift []).more _)
    (f.mp (.here _ _))

def verifies (D : Reflection) (sat : Form 1) : Form 0 :=
  .imp ltSentence (.all (.imp D.accepted sat))

def returns (D : Reflection) (sat : Form 1) : Form 0 :=
  .imp ltSentence (.all (.imp (.and D.shape sat) D.truth))

/-- §§17–19, separating pure soundness from witness extraction. -/
theorem lower (D : Reflection) (sat : Form 1)
    (safe : PA (D.verifies sat)) (back : PA (D.returns sat)) :
    PA (.imp ltSentence D.rfn) := by
  have ht := Proof.here ltSentence []
  have s := (Proof.mp safe.closed ht).fresh
  have b := (Proof.mp back.closed ht).fresh
  have a := Proof.here D.accepted [ltSentence.lift]
  exact .intro (.gen (.intro (.mp (b.more _) (.pair (.fst a) (.mp (s.more _) a)))))

/-- Conditional assembly of the pure T_E version. This statement does not
assert any of its three required PA derivations. -/
theorem assemble (D : Reflection) (sat : Form 1)
    (gen : PA (D.generator sigma))
    (safe : PA (D.verifies sat)) (back : PA (D.returns sat)) :
    PA (.iff ltSentence D.rfn) :=
  .pair (D.lower sat safe back) (D.upper gen)

/-- The second comparison uses a translated proof in the upper direction.
A separate soundness argument is needed in the lower direction. -/
theorem assemble_two (E W : Reflection) (sat : Form 1)
    (gen : PA (E.generator sigma)) (tr : PA (E.maps W))
    (safeE : PA (E.verifies sat)) (safeW : PA (W.verifies sat))
    (backE : PA (E.returns sat)) (backW : PA (W.returns sat)) :
    PA (.and (.iff ltSentence E.rfn) (.iff ltSentence W.rfn)) := by
  have u : PA (.imp W.rfn ltSentence) := (transfer tr).chain (E.upper gen)
  exact .pair (E.assemble sat gen safeE backE) (.pair (W.lower sat safeW backW) u)

end Reflection
end Laver.Arith
