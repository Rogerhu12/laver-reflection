import LTF.A.Generator
import LTF.A.SubstituteFixed
import LTF.I.Upper
import LTF.I.Translate
import LTF.B.Graph

/-! Integration test in a joint tree. Use the actual arithmetic substitution
predicate and the actual translation. Use the fixed proof predicate with
all three checked formats, and the original projection of the output graph. -/
namespace LTF.B.Integration
open Laver.Arith LTF.A.Outer Internal

def backend : Backend := ⟨I.translation I.Translate.ordinary, prfTE⟩

theorem verifier (d q : Nat) :
    denotes backend.prfTE d q ↔ Prf_TE d q = true := prfTE_iff _ _

theorem same_on_numbers (ρ : Env 2) : prfTE.eval ρ ↔ scanForm.eval ρ :=
  (prfTE_spec ρ).trans (scanForm_spec ρ).symm

theorem closed_translation (k q : Nat) :
    denotes backend.translate (A.substCode A.sigmaBlock.code (A.Code.cons k 0)) q ↔
      q = sigmaCode k :=
  I.translation_fixed I.Translate.ordinary (A.substCode_sigmaBlock k).symm q

theorem graph_total (c : UpperInput) : PA (GraphTotal (dGraph c)) := by
  rw [GraphTotal,bin,dGraph_sub]
  exact dGraph_total c

private def body (c : UpperInput) (k r u q : Term n) : Form n :=
  .and (bin (dGraph c) k r)
    (.and (instanceGraph fixed (A.Outer.single k) u)
      (.and (bin backend.translate u q) (bin backend.prfTE r q)))

private theorem sub_body (c : UpperInput) (k r u q : Term n) (s : Args n m) :
    (body c k r u q).sub s = body c (k.sub s) (r.sub s) (u.sub s) (q.sub s) := by
  simp only [body,Form.and,Form.sub,bin_sub,instance_sub,A.Outer.single,consT_sub]
  rfl

private def pair (c : UpperInput) (k r : Term n) : Form n :=
  .ex (.ex (body c k.lift.lift r.lift.lift (.var 1) (.var 0)))

private theorem sub_pair (c : UpperInput) (k r : Term n) (s : Args n m) :
    (pair c k r).sub s = pair c (k.sub s) (r.sub s) := by
  simp only [pair,Form.ex,Form.sub,sub_body,A.Outer.lift_sub]
  rfl

private theorem atOutput (c : UpperInput) (s : I.SubstituteFixed) :
    Proof [.and (I.emitted c) (prfAt (.var 1) (.var 0))]
      (pair c (.var 2) (.var 1)) := by
  let packet := Form.and (I.emitted c) (prfAt (.var 1) (.var 0))
  have one := proof_sub (Proof.fresh s) (m := 3) (fun _ => .var 2)
  simp only [Form.ex,Form.sub,instance_sub] at one
  have code : Proof [packet] (.ex (instanceGraph fixed (A.Outer.single (.var 3)) (.var 0))) :=
    one.closed
  have h := Proof.here packet []
  have hg := graph_intro c (.var 2) (.var 1) (.var 0) h.fst
  have hv := wk h.snd
  have hg' := wk hg
  rw [Form.lift,sub_prfAt] at hv
  rw [Form.lift,sub_graphAt] at hg'
  have ht := (Proof.intro (Proof.intro (I.translateOutput I.Translate.ordinary c))).closed
    (Γ := raiseCtx [packet])
  have he := wk h.fst
  apply Generator.map code
  apply Proof.exI (.var 1)
  rw [Form.inst,sub_body]
  have hp : Proof (raiseCtx [packet]) (bin backend.prfTE (.var 2) (.var 1)) := by
    rw [bin,show backend.prfTE = prfTE from rfl,prfTE_sub]
    exact hv
  have hd : Proof (raiseCtx [packet]) (bin (dGraph c) (.var 3) (.var 2)) := by
    rw [bin,dGraph_sub]
    exact hg'
  exact .pair (hd.more _) (.pair (.here _ _)
    (.pair (((ht.mp he).more _).mp (.here _ _)) (hp.more _)))

/-- The input from A only constructs the arithmetic instance. It makes
no assertion about the verifier, translation, graph or generator. -/
theorem run (c : UpperInput) : PA (GraphRun backend (dGraph c)) := by
  apply Proof.gen
  change Proof [] (.ex (pair c (.var 1) (.var 0)))
  apply Generator.map (Proof.fresh (generator_PA c))
  apply Proof.exE (Proof.here _ _)
  rw [Form.lift,sub_pair]
  exact (atOutput c A.Outer.substituteFixed).weak (by simp; exact .inl rfl)

theorem generate (c : UpperInput) : PA (Generated backend) :=
  generated_of_graph backend (dGraph c) (run c)

end LTF.B.Integration
