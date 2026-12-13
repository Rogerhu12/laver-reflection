import LTF.D.GuardRead
import LTF.D.HitTransfer
import LTF.D.ActionDomain
import LTF.D.ComposeAction

/-! The row of a prefix witness is chosen after the prefix index.
These rules introduce and eliminate that quantifier in witnessesF. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Coordinates (actionSub hitSub transport familyLift)
variable {n m : Nat} {Γ : Context n} {H s M x a U V i j : Term n}

theorem fixesSub (s M a x : Term n) (σ : Laver.Arith.Sub n m) :
    (fixesF s M a x).sub σ =
      fixesF (s.sub σ) (M.sub σ) (a.sub σ) (x.sub σ) := by
  simp only [fixesF, below, fixBody, Form.sub, actionSub, Term.sub, upTerm] <;> rfl

theorem transportSub (i s M a U V : Term n) (σ : Laver.Arith.Sub n m) :
    (transport i s M a U V).sub σ = transport (i.sub σ) (s.sub σ)
      (M.sub σ) (a.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [transport, below, Form.sub, hitSub, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem raiseTransport (h : Proof Γ (transport i s M a U V)) :
    Proof (raiseCtx Γ) (transport i.lift s.lift M.lift a.lift U.lift V.lift) := by
  have k := shiftProof h
  simp only [Form.lift, transportSub, shiftEq] at k
  exact k

theorem hitAt (h : Proof Γ (transport i s M a U V)) (b : Proof Γ (.lt j (Laver.Arith.next i))) :
    Proof Γ (hitF s M a U V j) := by
  have k := specializeBelow h b
  simp only [Form.inst, hitSub, Term.sub, unplug] at k
  exact k

theorem transportBefore (h : Proof Γ (transport H s M a U V)) (b : Proof Γ (.lt i H)) :
    Proof Γ (transport i s M a U V) :=
  ((restrictImp i (Laver.Arith.next H) (hitF s.lift M.lift a.lift U.lift V.lift
    (var 0))).closed.mp (ltTrans b (selfNext H))).mp h

def rowAt (s M x U V i a : Term n) : Form n :=
  .and (.and (.lt a (two s)) (fixesF s M a x))
    (.and (transport i s M a U V) (guardF s M a V i))

def hasRowAt (s M x U V i : Term n) : Form n :=
  .ex (rowAt s.lift M.lift x.lift U.lift V.lift i.lift (var 0))

theorem rowAtSub (s M x U V i a : Term n) (σ : Laver.Arith.Sub n m) :
    (rowAt s M x U V i a).sub σ = rowAt (s.sub σ) (M.sub σ)
      (x.sub σ) (U.sub σ) (V.sub σ) (i.sub σ) (a.sub σ) := by
  simp only [rowAt, Form.and, Form.sub, fixesSub, transportSub, guardSub, two, Term.sub]

theorem hasRowSub (s M x U V i : Term n) (σ : Laver.Arith.Sub n m) :
    (hasRowAt s M x U V i).sub σ = hasRowAt (s.sub σ) (M.sub σ)
      (x.sub σ) (U.sub σ) (V.sub σ) (i.sub σ) := by
  simp only [hasRowAt, Form.ex, Form.sub, rowAtSub, Term.sub, upTerm] <;> rfl

theorem hasRowLift (s M x U V i : Term n) :
    (hasRowAt s M x U V i).lift =
      hasRowAt s.lift M.lift x.lift U.lift V.lift i.lift := by
  simp only [Form.lift, hasRowSub, shiftEq]

theorem putRowAt (h : Proof Γ (rowAt s M x U V i a)) :
    Proof Γ (hasRowAt s M x U V i) := by
  apply Proof.exI a
  simp only [Form.inst, rowAtSub, unplug, Term.sub]
  exact h

theorem raiseRowAt (h : Proof Γ (rowAt s M x U V i a)) :
    Proof (raiseCtx Γ) (rowAt s.lift M.lift x.lift U.lift V.lift i.lift a.lift) := by
  have k := shiftProof h
  simp only [Form.lift, rowAtSub, shiftEq] at k
  exact k

theorem rowsEq (H s M x U V : Term n) :
    witnessesF H s M x U V =
      below H (hasRowAt s.lift M.lift x.lift U.lift V.lift (var 0)) := by
  rw [witnessesF, Coordinates.fixedShift]
  rfl

theorem useRowAt (h : Proof Γ (witnessesF H s M x U V)) (b : Proof Γ (.lt i H)) :
    Proof Γ (hasRowAt s M x U V i) := by
  rw [rowsEq] at h
  have k := specializeBelow h b
  simp only [Form.inst, hasRowSub, unplug, Term.sub] at k
  exact k

theorem raiseFamily (h : Proof Γ (witnessesF H s M x U V)) :
    Proof (raiseCtx Γ) (witnessesF H.lift s.lift M.lift x.lift U.lift V.lift) := by
  have k := shiftProof h
  rw [familyLift] at k
  exact k

end LTF.D.Internal.Exact
