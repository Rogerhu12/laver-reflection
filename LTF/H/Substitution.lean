import LTF.H.Certificate
import LTF.H.Decode
import LTF.H.Propagate

/-! # Substitution with the same closed instance

In the context of `newRow`, both derivations use the output in slot 3.
The new proof and translation slots are arbitrary. The independent
instance already contains the formation evidence needed for this direction. -/
namespace LTF.H
open LTF.A.Model
open Laver.Arith (Form Proof PA)
open LTF.I.Direct (independent implementation Substitution newRow)

variable {M : Type} [Ops M] [IsPA M]

theorem inst_of_success (ρ : Fin 5 → M) (h : sat ρ independent.inst)
    (η : Fin 5 → M) (hb : η 4 = ρ 4) (ha : η 3 = ρ 3) (hu : η 1 = ρ 1) :
    sat η implementation.inst := by
  obtain ⟨k,p,q,B,c,l,src,dst,tape,root⟩ := read_inst ρ h
  obtain ⟨m,len⟩ := length_exists (ρ 3)
  change sat η (A.Outer.instanceGraph (.var 4) (.var 3) (.var 1))
  rw [sat_instanceGraph]
  simp only [val, hb, ha, hu, src, dst]
  exact ⟨m,len,tape.formed root len,k,p,q,rfl,rfl,tape.cert root⟩

private theorem open_seven {p : Form 7}
    (h : ∀ (D : Type) [Ops D] [IsPA D] (b a d u q e v : D),
      sat (ext v (ext e (ext q (ext u (ext d (ext a (ext b Fin.elim0))))))) p) :
    Proof [] p := by
  have t : PA (.all (.all (.all (.all (.all (.all (.all p))))))) := by
    apply completeness
    intro D ops pa
    exact h D
  exact t.fresh.fresh.fresh.fresh.fresh.fresh.fresh

/-- The second premise of `LTF.I.Direct.target_iff`. The lifts and
`newRow` select exactly the same source, assignment and output codes. -/
theorem substitution : Substitution independent implementation := by
  apply open_seven
  intro D ops pa b a d u q e v
  simp only [sat, sat_lift, sat_sub]
  intro _ inst
  exact inst_of_success _ inst _ rfl rfl rfl

end LTF.H
