import LTF.B.Verifier
import LTF.B.GraphSub
import LTF.B.RawMeta
import LTF.B.Rules

namespace LTF.B.Raw
open Laver.Arith Internal
variable {n m : Nat}

/-- Check both redundant coordinates before using a tape in arithmetic splicing. -/
def checked (u : RecT n) (a : Term n) : Form n :=
  .and ((verify embedding).graph (pairT u.tape a) (.num 1))
    (Raw.meta.graph u.tape (pairT u.span u.len))

theorem sub_checked (s : Sub n m) (u : RecT n) (a : Term n) :
    (checked u a).sub s = checked (u.sub s) (a.sub s) := by
  simp only [checked,Form.and,Form.sub,A.sub_graph,sub_pairT]
  rfl

private theorem coordinates (d w l q : Nat) :
    Prf TE d q = true ∧ cons w l = Raw.meta.run d ↔
      recordOk TE (fields d w l q) = true := by
  rw [recordOk_unpack,Prf_iff]
  constructor
  · rintro ⟨⟨p,a,rfl,rfl,h⟩,hm⟩
    rw [meta_run,cons_inj] at hm
    exact ⟨p,a,rfl,hm.1,hm.2,rfl,h⟩
  · rintro ⟨p,a,rfl,rfl,rfl,rfl,h⟩
    exact ⟨⟨p,a,rfl,rfl,h⟩,(meta_run p).symm⟩

theorem checked_eval (ρ : Env n) (u : RecT n) (a : Term n) :
    (checked u a).eval ρ ↔ recordOk TE ((verified u a).eval ρ) = true := by
  rw [checked,Form.eval_and,(verify embedding).spec,Raw.meta.spec,eval_pairT,
    eval_pairT,Term.eval,eq_comm (a := 1),verify_iff,eval_verified]
  exact coordinates _ _ _ _

end LTF.B.Raw
