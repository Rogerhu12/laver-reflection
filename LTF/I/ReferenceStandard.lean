import LTF.I.ReferenceBridge

/-! Standard-model regression test of the two exact rechecking obligations.
The width and length of the middle tape come from its own accepted record.
These eval results are deliberately separate from empty-context Proof. -/
namespace LTF.I.References
open Laver.Arith (Term Env)
open LTF.B LTF.B.Internal LTF.B.Internal.Replay

private theorem extendChecked {n : Nat} (ρ : Env n) (p u : RecT n) (b a : Term n)
    (hp : recordOk TE ((verified p b).eval ρ) = true)
    (hu : recordOk TE ((verified u a).eval ρ) = true) :
    Prf_TE ((u.tape.eval ρ) + (u.span.eval ρ) * (p.tape.eval ρ)) (a.eval ρ) = true := by
  rw [eval_verified] at hp hu
  obtain ⟨P,B,hp',_,_,_,okP⟩ := recordOk_unpack.mp hp
  obtain ⟨U,A,hu',hw,_,ha,okU⟩ := recordOk_unpack.mp hu
  rw [hu',hw,hp',ha,← tapeCode_append,Prf_TE,Prf_code]
  exact check_append okU (check_iff.mp okP).1

theorem fixedCarry_eval (ρ : Env 8) : fixedCarry.eval ρ := by
  let t : RecT 8 := ⟨.var 0,.var 1,.var 2,.var 7⟩
  let u : RecT 8 := ⟨.var 3,.var 4,.var 5,.var 6⟩
  let b : Term 8 := nodeT 3 [.var 6,.var 7]
  intro ht hu
  exact (prfAt_eval ρ (.add u.tape (.mul u.span t.tape)) (.var 6)).mpr
    (extendChecked ρ t u b (.var 6) (Splice.horn_checked fixed_valid ρ t b ht)
      (Splice.horn_checked fixed_valid ρ u (.var 6) hu))

theorem mixedCarry_eval (ρ : Env 12) : mixedCarry.eval ρ := by
  let t : RecT 12 := ⟨.var 0,.var 1,.var 2,.var 11⟩
  let u : RecT 12 := ⟨.var 3,.var 4,.var 5,.var 9⟩
  let v : RecT 12 := ⟨.var 6,.var 7,.var 8,.var 10⟩
  let a : Term 12 := .var 10
  let b : Term 12 := .var 9
  let j : Term 12 := nodeT 3 [a,.var 11]
  let m := mpT t u b j
  intro ht hu hv
  have hm := Splice.mp_checked ρ t u b j
    (Splice.horn_checked fixed_valid ρ t (nodeT 3 [b,j]) ht)
    ((Raw.checked_eval ρ u b).mp hu)
  have he := extendChecked ρ m v j a hm (Splice.horn_checked fixed_valid ρ v a hv)
  rw [eval_verified] at hm
  exact (Laver.Arith.Form.eval_and ..).mpr
    ⟨(prfAt_eval ρ m.tape j).mpr (recordOk_fields_iff.mp hm).1,
     (prfAt_eval ρ (.add v.tape (.mul v.span m.tape)) a).mpr he⟩

end LTF.I.References
