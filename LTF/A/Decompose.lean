import LTF.A.Reflection
import LTF.A.PairPA

/-! Discharge the two existential code fields *in PA*. This uses injectivity
of cons for arbitrary open terms, not uniqueness at standard arguments.
The residual check has just the exact suffix and bounded evaluation. -/
namespace LTF.A.Outer
open Laver.Arith (Term Form Context Proof PA)
variable {n : Nat} {Γ : Context n}

namespace Unpack

theorem rewrite_slot (p : Form (n+1)) (t : Term n) :
    Proof ([] : Context (n+1)) (.imp (.eq (.var 0) t.lift) (.imp p (p.inst t).lift)) := by
  apply Proof.intro
  apply Proof.intro
  have u := Proof.replace (p.sub (Laver.Arith.Sub.shift n).up)
    ((Proof.here (.eq (.var 0) t.lift) []).more p)
  rw [open_up] at u
  change Proof _ ((p.inst t).sub (Laver.Arith.Sub.shift n))
  rw [sub_inst,term_shift]
  exact u (.here _ _)

def rawTwo : Term n := .add (.add (.num 0) (.num 1)) (.num 1)
def rawPair (s t : Term n) := Term.mul (.pow rawTwo s) (.add (.mul rawTwo t) (.num 1))

theorem adjust (s t : Term n) : Proof Γ (.eq (rawPair s t) (consT s t)) := by
  have e : Proof Γ (.eq rawTwo (.num 2)) :=
    symm (trans (.base (.numeral 1)) (Order.congrS (.base (.numeral 0))))
  exact mulCong (powCong e (.refl _)) (Order.congrS (mulCong e (.refl _)))

theorem two_fields (i j : Nat) (p : Form (n+2)) :
    Proof Γ (.iff
      (.ex (.ex (.and (.eq (.num (Code.cons i j)) (rawPair (.var 1) (.var 0))) p)))
      ((p.inst (.num j)).inst (.num i))) := by
  have lit {r : Nat} {Δ : Context r} :
      Proof Δ (.eq (consT (.num i) (.num j)) (.num (Code.cons i j))) := by
    have d := norm (Γ := []) (consT (.num i) (.num j))
    exact (proof_sub d (show Args 0 r from Fin.elim0)).closed
  apply Proof.pair
  · apply Proof.intro
    apply Proof.exE (Proof.here _ _)
    apply Proof.exE (Proof.here _ _)
    have imp : Proof ([] : Context (n+2))
        (.imp (.eq (.var 1) (.num i)) (.imp (p.inst (.num j)).lift
          ((p.inst (.num j)).inst (.num i)).lift.lift)) :=
      wk (rewrite_slot (p.inst (.num j)) (.num i))
    have aux {Δ : Context (n+2)}
        (h : Proof Δ (.and (.eq (.num (Code.cons i j)) (rawPair (.var 1) (.var 0))) p)) :
        Proof Δ ((p.inst (.num j)).inst (.num i)).lift.lift := by
      have he := PairPA.injective (.var 1) (.var 0) (.num i) (.num j)
        (trans (symm (adjust _ _)) (trans (symm h.fst) (symm lit)))
      exact (imp.closed.mp he.fst).mp
        (((rewrite_slot p (.num j)).closed.mp he.snd).mp h.snd)
    exact aux (.here _ _)
  · apply Proof.intro
    apply Proof.exI (.num i)
    apply Proof.exI (.num j)
    apply Proof.pair
    · exact trans (symm lit) (symm (adjust (.num i) (.num j)))
    · have e : ((p.sub (Laver.Arith.Sub.plug (.num i)).up).inst (.num j)) =
          (p.inst (.num j)).inst (.num i) :=
        (sub_inst p (.num j) (.plug (.num i))).symm
      exact e.symm ▸ (Proof.here _ _)

end Unpack

/-- Slots are matrix, block length, original block, assignment and extended
assignment. The old block slot is unused following the equality check. -/
def tailTest : Form 5 :=
  .and (dropG (.var 4) (.var 1) (.var 3)).toFm.out
    (truthBdG (.var 0) (.var 4)).out

def tailBody (b a z : Term n) := tailTest.sub (three b a z).up.up

def direct (i j : Nat) (a z : Term n) :=
  ((tailBody (.num (Code.cons i j)) a z).inst (.num j)).inst (.num i)

theorem direct_iff (i j : Nat) (a z : Term n) :
    Proof Γ (.iff (payload (.num (Code.cons i j)) a z) (direct i j a z)) :=
  Unpack.two_fields i j (tailBody (.num (Code.cons i j)) a z)

theorem direct_spec (i j : Nat) (a z : Term n) (ρ : Env n) :
    (direct i j a z).eval ρ ↔
      (i ≤ Code.length (z.eval ρ) ∧ Code.drop (z.eval ρ) i = a.eval ρ) ∧
      BEval.TrueAt j (z.eval ρ) := by
  rw [direct,Form.eval_inst,Form.eval_inst,tailBody,Form.eval_sub,tailTest,Form.eval_and,
    Fm.eval_out,Bd.eval_toFm,dropG_spec,Fm.eval_out,truthBdG_trueAt]
  rw [Laver.Arith.Sub.pull_up,Laver.Arith.Sub.pull_up]
  rfl

def readBlock (i j : Nat) (a : Term n) :=
  Form.ex (direct i j a.lift (.var 0))

theorem readBlock_iff (i j : Nat) (a : Term n) :
    Proof Γ (.iff (truth (.num (Code.cons i j)) a) (readBlock i j a)) := by
  apply Proof.pair
  · apply Proof.intro
    apply Proof.exE (Proof.here _ _)
    have d : Proof ([] : Context (n+1)) (.imp
        (payload (.num (Code.cons i j)) a.lift (.var 0)) (direct i j a.lift (.var 0))) :=
      (direct_iff i j _ _).fst
    apply Proof.exI (.var 0)
    rw [open_up]
    exact d.closed.mp (.here _ _)
  · apply Proof.intro
    apply Proof.exE (Proof.here _ _)
    apply Proof.exI (.var 0)
    rw [open_up]
    exact (direct_iff i j a.lift (.var 0)).snd.mp (.here _ _)

theorem readAll (i j : Nat) :
    PA (.all (.iff (truth (.num (Code.cons i j)) (single (.var 0)))
      (readBlock i j (single (.var 0))))) :=
  .gen (readBlock_iff i j _)

/-- Only the two-slot suffix and the bounded matrix remain on the right. -/
theorem readSigma :
    PA (.all (.iff (truth fixed (single (.var 0)))
      (readBlock 2 (encodeBd Laver.Arith.matrix).code (single (.var 0))))) :=
  readAll 2 (encodeBd Laver.Arith.matrix).code

end LTF.A.Outer
