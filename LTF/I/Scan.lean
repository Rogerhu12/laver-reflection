import LTF.I.Upper
import LTF.B.Verifier
import LTF.B.Certified

/-!
Use the entire tape scanner at the endpoint. The catalogue, which depends
on the fixed ZF tape, occurs only inside the PA deduction of generation.
-/
namespace LTF.I
open Laver.Arith
open A.Outer
open B.Internal

/-- Scope (q,d,k). Both assertions concern the same emitted pair. -/
def packet (c : B.UpperInput) : Form 3 :=
  .and (emitted c) (accepts (Replay.catalogue c) (.var 1) (.var 0))

/-- B's remaining local sequent. The third slot may be used to read the
shared trace. The conclusion only sees the two public arguments. -/
def CertifiedScan : Prop :=
  ∀ c : B.UpperInput, Proof [packet c] (bin B.scanForm (.var 1) (.var 0))

/-- The standard interpretation follows from B's two checker theorems.
This calculation is separate from the required deduction in PA. -/
theorem scan_packet_eval (c : B.UpperInput) (ρ : Env 3) (h : (packet c).eval ρ) :
    (bin B.scanForm (.var 1) (.var 0)).eval ρ := by
  rw [packet, Form.eval_and] at h
  rw [bin_eval, denotes, B.scanForm_spec]
  exact Replay.certificate_sound c ρ (.var 1) (.var 0) h.2

namespace Scan

/-- If B proves the general two-slot sequent it suffices by renaming.
The smaller obligation in CertifiedScan retains the output graph. -/
theorem restrict (h : ∀ c : B.UpperInput,
    Proof (n := 2) [accepts (Replay.catalogue c) (.var 0) (.var 1)]
      (bin B.scanForm (.var 0) (.var 1))) : CertifiedScan := by
  intro c
  have g := proof_sub (h c) (m := 3) (two (.var 1) (.var 0))
  rw [List.map_cons, List.map_nil, sub_accepts, bin_sub] at g
  exact (Proof.intro g).closed.mp (Proof.here (packet c) []).snd

def checker (ordinary : Form 2) : Backend := ⟨translation ordinary, B.scanForm⟩

private theorem closedCode (s : SubstituteFixed) (c : B.UpperInput) :
    Proof [packet c] (.ex (instanceGraph fixed (single (.var 3)) (.var 0))) := by
  have one : Proof (n := 1) [] (.ex (instanceGraph fixed (single (.var 1)) (.var 0))) :=
    Proof.fresh s
  have three := proof_sub one (m := 3) (fun _ => .var 2)
  simp only [Form.ex, Form.sub, instance_sub] at three
  exact three.closed

theorem check (ordinary : Form 2) (c : B.UpperInput) (s : SubstituteFixed)
    (v : CertifiedScan) :
    Proof [packet c] (checked (checker ordinary) fixed (single (.var 2)) (.var 1)) := by
  apply Proof.exE (closedCode s c)
  rw [Form.lift, checked_sub]
  have hv := wk (v c)
  rw [Form.lift, bin_sub] at hv
  have he := wk (Proof.here (packet c) []).fst
  have ht := (Proof.intro (Proof.intro (translateOutput ordinary c))).closed
    (Γ := raiseCtx [packet c])
  exact Upper.check (checker ordinary) _ _ _ (.var 0) (.var 1) (.here _ _)
    (((ht.mp he).more _).mp (.here _ _)) (hv.more _)

theorem generated (ordinary : Form 2) (c : B.UpperInput) (s : SubstituteFixed)
    (v : CertifiedScan) : PA (Generated (checker ordinary)) := by
  apply Proof.gen
  refine ((cert (Replay.catalogue c)).withGraph c).elimO (.var 0) _ ?_
    (Proof.fresh (Replay.certified c))
  simp only [Form.lift, Form.ex, Form.sub, checked_sub]
  apply Proof.exI (.var 1)
  rw [Form.inst, checked_sub]
  exact check ordinary c s v

end Scan

theorem scanUpper (ordinary : Form 2) (c : FixedProof) (a : SymbolicTruth)
    (s : SubstituteFixed) (v : CertifiedScan) :
    PA (.imp (RFN ⟨translation ordinary, B.scanForm⟩) ltSentence) := by
  obtain ⟨d⟩ := c
  exact A.Outer.upper _ (Scan.generated ordinary d s v) a

end LTF.I
