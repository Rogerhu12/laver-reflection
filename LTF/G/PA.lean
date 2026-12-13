import LT.Reflection

/-! Syntactic proof transformations. None of these deductions use
soundness in the standard natural numbers. -/
namespace LTF.G.Derivation
open Laver.Arith
variable {n : Nat} {Γ : Context n}

/-- p(i,...) is the arithmetic interpretation of a *fixed* sentence code
in level i, with the code parameters among the outer variables. -/
def backward (p : Form (n+1)) : Form n :=
  .all (.imp (p.sub (succSub n)) p)

/-- Induct in PA on the negation of truth, then specialize at an arbitrary
term. This transports truth down a nonstandard number of levels too. -/
theorem descend (p : Form (n+1)) (t : Term n)
    (step : Proof Γ (backward p)) (top : Proof Γ (p.inst t)) :
    Proof Γ (p.inst (.num 0)) := by
  apply Proof.reductio (q := p.inst t)
  · exact top.more _
  · let Δ := Form.neg (p.inst (.num 0)) :: Γ
    have base : Proof Δ ((Form.neg p).inst (.num 0)) :=
      Proof.here _ _
    have advance : Proof Δ (.all (.imp (.neg p) ((Form.neg p).sub (succSub n)))) := by
      apply Proof.gen
      apply Proof.intro
      change Proof _ (.neg (p.sub (succSub n)))
      apply Proof.negI (q := p)
      · have h : Proof (raiseCtx Δ) (.imp (p.sub (succSub n)) p) :=
          Proof.fresh (step.more _)
        exact ((h.more (.neg p)).more _).mp (.here _ _)
      · exact (Proof.here (.neg p) (raiseCtx Δ)).more _
    have allNeg : Proof Δ (.all (.neg p)) :=
      ((Proof.base (Peano.induction (.neg p))).mp base).mp advance
    exact allNeg.spec t

/-- Both outer variables are bound in the resulting PA sentence. Slot
zero of p is the level and slot one is the scheme index. -/
def lastLevel : Term 1 := .add (.var 0) (.num 3)
def schemaTransfer (p : Form 2) : Form 0 :=
  .all (.imp (backward p) (.imp (p.inst lastLevel) (p.inst (.num 0))))

theorem schemaTransferPA (p : Form 2) : PA (schemaTransfer p) := by
  apply Proof.gen
  apply Proof.intro
  apply Proof.intro
  exact descend p lastLevel ((Proof.here _ _).more _) (Proof.here _ _)

/-- The line checker can dispatch a line by proving the continuation
formula below. Each case is an open sequent, including modus ponens
and generalization under arbitrary updated assignments. -/
structure Lines (n : Nat) where
  prior : Form (n+1)
  valid : Form (n+1)
  logic : Form (n+1)
  zf : Form (n+1)
  instanceE : Form (n+1)
  mp : Form (n+1)
  gen : Form (n+1)

namespace Lines
variable (D : Lines n)
def casesAt : Form (n+1) :=
  .imp (.imp D.logic D.valid) (.imp (.imp D.zf D.valid)
    (.imp (.imp D.instanceE D.valid) (.imp (.imp D.mp D.valid)
      (.imp (.imp D.gen D.valid) D.valid))))

abbrev ctx (Γ : Context n) := D.prior :: raiseCtx Γ

structure Local (Γ : Context n) : Prop where
  start : Proof Γ (D.prior.inst (.num 0))
  dispatch : Proof (D.ctx Γ) D.casesAt
  logic : Proof (D.ctx Γ) (.imp D.logic D.valid)
  zf : Proof (D.ctx Γ) (.imp D.zf D.valid)
  instanceE : Proof (D.ctx Γ) (.imp D.instanceE D.valid)
  mp : Proof (D.ctx Γ) (.imp D.mp D.valid)
  gen : Proof (D.ctx Γ) (.imp D.gen D.valid)
  append : Proof (D.ctx Γ) (.imp D.valid (D.prior.sub (succSub n)))

theorem allLines (H : D.Local Γ) : Proof Γ (.all D.prior) := by
  have line : Proof (D.ctx Γ) D.valid :=
    ((((H.dispatch.mp H.logic).mp H.zf).mp H.instanceE).mp H.mp).mp H.gen
  have step : Proof Γ (.all (.imp D.prior (D.prior.sub (succSub n)))) :=
    Proof.gen (Proof.intro (H.append.mp line))
  exact ((Proof.base (Peano.induction D.prior)).mp H.start).mp step

end Lines
#check schemaTransferPA
#check Lines.allLines
#print axioms schemaTransferPA
#print axioms Lines.allLines
end LTF.G.Derivation
