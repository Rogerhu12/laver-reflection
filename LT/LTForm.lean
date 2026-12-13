import LT.Syntax

/-!
An actual closed arithmetical sentence for LT. The matrix has no unbounded
quantifier. All indices under the three leading binders are statically checked.
-/

namespace Laver.Arith

open Certificate
open Term (var num add mul pow)

variable {n : Nat}

def digitF (B code i x : Term n) : BForm n :=
  let P := pow B i
  .and (.lt x B) (.ex (add code (num 1)) (.ex P.lift
    (.eq code.lift.lift
      (add (var 0) (mul P.lift.lift (add x.lift.lift (mul B.lift.lift (var 1))))))))

theorem digitF_eval (ρ : Env n) (B code i x : Term n) :
    (digitF B code i x).eval ρ ↔ Digit (B.eval ρ) (code.eval ρ) (i.eval ρ) (x.eval ρ) := by
  simp only [digitF, BForm.eval, Term.eval, Term.eval_lift, Digit]
  rfl

def cellF (d code a b x : Term n) : BForm n :=
  digitF (add d (num 1)) code (add b (mul d a)) x

theorem cellF_eval (ρ : Env n) (d code a b x : Term n) :
    (cellF d code a b x).eval ρ ↔
      Cell (d.eval ρ) (code.eval ρ) (a.eval ρ) (b.eval ρ) (x.eval ρ) :=
  digitF_eval ρ _ _ _ _

def smallF (d code : Term n) : BForm n :=
  .all d (.all d.lift (.ex d.lift.lift
    (cellF d.lift.lift.lift code.lift.lift.lift (var 2) (var 1) (var 0))))

def firstF (d code : Term n) : BForm n :=
  let a : Term (n+1) := var 0
  let next := add a (num 1)
  .all d (.and
    (.imp (.lt next d.lift) (cellF d.lift code.lift a (num 1) next))
    (.imp (.eq next d.lift) (cellF d.lift code.lift a (num 1) (num 0))))

/-- At the innermost point (w,z,y,x,c,b,a) occupy slots 0 through 6. -/
def distribF (d code : Term n) : BForm n :=
  let d₂ := d.lift.lift
  let d₃ := d₂.lift
  let d₄ := d₃.lift
  let d₅ := d₄.lift
  let d₆ := d₅.lift
  let C := cellF d₆.lift code.lift.lift.lift.lift.lift.lift.lift
  let a : Term (n+7) := var 6
  let b : Term (n+7) := var 5
  let c : Term (n+7) := var 4
  let x : Term (n+7) := var 3
  let y : Term (n+7) := var 2
  let z : Term (n+7) := var 1
  let w : Term (n+7) := var 0
  let check := BForm.and (C b c x) (.and (C a b y) (.and (C a c z) (.and (C a x w) (C y z w))))
  .all d (.all d.lift (.all d₂ (.ex d₃ (.ex d₄ (.ex d₅ (.ex d₆ check))))))

def validF (d code : Term n) : BForm n :=
  .and (smallF d code) (.and (firstF d code) (distribF d code))

theorem validF_eval (ρ : Env n) (d code : Term n) :
    (validF d code).eval ρ ↔ Valid (d.eval ρ) (code.eval ρ) := by
  simp only [validF, smallF, firstF, distribF, BForm.eval, cellF_eval, Term.eval_lift, Term.eval,
    Valid]
  rfl

def certF (k s code : Term n) : BForm n :=
  let d := pow (num 2) s
  let bound := pow (num 2) k
  let last := BForm.all bound (.imp (.lt (num 0) (var 0))
    (.neg (cellF d.lift code.lift (num 1) (var 0) (num 0))))
  .and (.lt (num 0) s) (.and (.lt code (pow (add d (num 1)) (mul d d)))
    (.and (validF d code) (.and (.neg (.lt d bound)) last)))

theorem certF_eval (ρ : Env n) (k s code : Term n) :
    (certF k s code).eval ρ ↔ Cert (k.eval ρ) (s.eval ρ) (code.eval ρ) := by
  simp only [certF, BForm.eval, validF_eval, cellF_eval, Term.eval_lift, Term.eval, Cert]
  rfl

/-- With the bound variables ordered (code, level, threshold). -/
def matrix : BForm 3 := certF (var 2) (var 1) (var 0)

/-- The fixed Σ₁ instance from §1.5, with one free slot for k. -/
def sigma : Form 1 := .ex (.ex matrix.toForm)

/-- The object-language Π₂ sentence. -/
def ltSentence : Form 0 := .all sigma

abbrev empty : Env 0 := Fin.elim0

theorem matrix_correct (k s c : Nat) :
    matrix.eval (push c (push s (push k empty))) ↔ Cert k s c :=
  certF_eval (push c (push s (push k empty))) _ _ _

theorem sigma_correct (k : Nat) :
    sigma.eval (push k empty) ↔ ∃ s, 1 ≤ s ∧ 2^k ≤ period s := by
  simp only [sigma, Form.eval_ex, BForm.toForm_correct, matrix_correct, cert_iff]

/-- Standard-model adequacy, not a claim that PA proves LT. -/
theorem ltSentence_correct : ltSentence.eval empty ↔ Laver.LT := by
  rw [ltSentence, Form.eval]
  exact forall_congr' sigma_correct

end Laver.Arith
