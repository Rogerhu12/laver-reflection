import LTF.D.Reach

/-! Extract an orbit in the exact radix used by the trial checker. -/
namespace LTF.D.Internal.Path

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK orbit radix)

variable {n : Nat} {Γ : Context n} {k s M B x : Term n}

def actual (k s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (.ex
    (.and (.lt (var 1) (radix s.lift.lift k.lift.lift))
      (.and (orbit k.lift.lift s.lift.lift M.lift.lift (var 1))
        (.and (readF s.lift.lift (var 1) k.lift.lift (var 0)) (.lt (var 0) s.lift.lift))))))

theorem actualEq (k s M : Term n) :
    actual k s M = Form.and (tableOK s M) (path s s M k) := by rfl

theorem realize (h : Proof Γ (stage k s M)) : Proof Γ (actual k s M) := by
  rw [actualEq]
  exact .pair h.fst (specializeStage h (noSelf s))

theorem direct (k s M : Term n) : Proof [] (.imp (stage k s M) (actual k s M)) :=
  .intro (realize (.here _ _))

def baseSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (actual (var 2) (var 1) (var 0)))))

theorem baseProof : PA baseSentence := by
  apply Proof.intro
  apply Proof.gen
  have h := ((proof.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx (direct (var 2) (var 1) (var 0) (n := 3)))).closed.mp h

end LTF.D.Internal.Path
