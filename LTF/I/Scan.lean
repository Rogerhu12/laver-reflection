import LTF.I.Endpoint
import LTF.A.TruthEquation

/-! Eliminate both output witnesses together, retaining exactly the
proof tapes checked by B's fixed binary predicate. -/
namespace LTF.I
open Laver.Arith
open A.Outer

namespace Scan

def packet (c : B.UpperInput) : Form 3 :=
  .and (emitted c) (B.prfAt (.var 1) (.var 0))

theorem verified (c : B.UpperInput) :
    Proof [packet c] (bin B.prfTE (.var 1) (.var 0)) := by
  rw [bin, B.prfTE_sub]
  exact (Proof.here (packet c) []).snd

private theorem closedCode (s : SubstituteFixed) (c : B.UpperInput) :
    Proof [packet c] (.ex (instanceGraph fixed (single (.var 3)) (.var 0))) := by
  have one : Proof (n := 1) [] (.ex (instanceGraph fixed (single (.var 1)) (.var 0))) :=
    Proof.fresh s
  have three := proof_sub one (m := 3) (fun _ => .var 2)
  simp only [Form.ex, Form.sub, instance_sub] at three
  exact three.closed

theorem check (c : B.UpperInput) (s : SubstituteFixed) :
    Proof [packet c] (checked fixedBackend fixed (single (.var 2)) (.var 1)) := by
  apply Proof.exE (closedCode s c)
  rw [Form.lift, checked_sub]
  have hv := wk (verified c)
  rw [Form.lift, bin_sub] at hv
  have he := wk (Proof.here (packet c) []).fst
  have ht := (Proof.intro (Proof.intro (translateOutput Translate.ordinary c))).closed
    (Γ := raiseCtx [packet c])
  exact Upper.check fixedBackend _ _ _ (.var 0) (.var 1) (.here _ _)
    (((ht.mp he).more _).mp (.here _ _)) (hv.more _)

theorem generated (c : B.UpperInput) (s : SubstituteFixed) : PA (Generated fixedBackend) := by
  apply Proof.gen
  refine (B.verification.withGraph c).elimO (.var 0) _ ?_
    (Proof.fresh (B.generator_PA c))
  simp only [Form.lift, Form.ex, Form.sub, checked_sub]
  apply Proof.exI (.var 1)
  rw [Form.inst, checked_sub]
  exact check c s

end Scan

theorem fixedUpper (c : FixedProof) (s : SubstituteFixed) :
    PA (.imp reflection ltSentence) := by
  obtain ⟨tape⟩ := c
  exact A.Outer.upper_of_generated fixedBackend (Scan.generated tape s)

end LTF.I
