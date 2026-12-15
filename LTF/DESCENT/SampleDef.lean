import LTF.DESCENT.SampleBudget
import LTF.DESCENT.SampleUniform

/-! Specializations of uniform definability to fixed relations
and to the two finite masks of the trial. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

private theorem fixedDef {E : M → M → Prop} (de : Definable₂ E) :
    Definable₄ (fun (_ _ : M) i j => E i j) :=
  app₂ de (dt_var 2) (dt_var 3)

theorem sampleDef {E R F : M → M → Prop}
    (de : Definable₂ E) (dr : Definable₂ R) (df : Definable₂ F) :
    Definable₂ (fun k u => Sample k E R F u) :=
  app₄ (R := fun k (_ _ : M) u => Sample k E R F u)
    (sampleUniform (fixedDef de) (fixedDef dr) (fixedDef df))
    (dt_var 0) (dt_const (num 0)) (dt_const (num 0)) (dt_var 1)

private theorem maskAddress (tag : Nat) :
    Definable₄ (fun v (_ : M) i j => bit v (Trial.address tag i j)) :=
  dp_bit (dt_var 0)
    (dt_pair (dt_const _) (dt_pair (dt_var 2) (dt_pair (dt_var 3) (dt_const _))))

private theorem maskTruth :
    Definable₄ (fun (_ : M) f c e => bit f (pair c e)) :=
  dp_bit (dt_var 1) (dt_pair (dt_var 2) (dt_var 3))

theorem maskSample :
    Definable₄ (fun k v f u : M => Sample k (Trial.E (bit v)) (Trial.R (bit v))
      (fun c e => bit f (pair c e)) u) :=
  sampleUniform (maskAddress 0) (maskAddress 1) maskTruth

private theorem dtBudget {n : Nat} {i : (Fin n → M) → M} (di : DT i) :
    DT (fun env => budget (i env)) := by
  have dr : DT (fun env => rim (i env)) := dt_pair di (dt_const _)
  exact dt_pair (dt_const _) (dt_pair dr (dt_pair dr dr))

theorem qDef : Definable₄ (fun k v f (_ : M) => Q k (bit v) (bit f)) := by
  unfold Definable₄ Q
  apply dp_ex
  apply dp_all
  exact dp_imp (dp_lt (dtBudget (dt_var 0)) (dt_var 2))
    (app₄ maskSample (dt_var 0) (dt_var 3) (dt_var 4) (dt_var 1))

#print axioms sampleDef
#print axioms qDef
end LTF.DESCENT.Readout
