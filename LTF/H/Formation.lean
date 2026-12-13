import LTF.H.Decode
import LTF.H.Propagate

/-! # From independent substitution to the implementation's formation test -/
namespace LTF.H
open LTF.A.Model
open Laver.Arith (Form Proof PA)
open LTF.I.Direct (independent implementation newTape Formation)

variable {M : Type} [Ops M] [IsPA M]

theorem shape_of_success (ρ : Fin 3 → M) (h : sat ρ independent.shape)
    (η : Fin 3 → M) (hb : η 2 = ρ 2) (ha : η 1 = ρ 1) :
    sat η implementation.shape := by
  obtain ⟨k,p,q,B,c,l,eqb,tape,root⟩ := read_shape ρ h
  obtain ⟨m,len⟩ := length_exists (ρ 1)
  change sat η (A.Outer.shape (.var 2) (.var 1))
  rw [A.Outer.shape, sat_ex]
  refine ⟨m, ?_⟩
  rw [sat_and, sat_len, sat_formed, val_lift, val_lift]
  change Drops (η 1) m (num 0) ∧ Formed (η 2) m
  rw [ha, hb, eqb]
  exact ⟨len, tape.formed root len⟩

/-- Close the four free variables before applying completeness. -/
private theorem open_four {p : Form 4}
    (h : ∀ (D : Type) [Ops D] [IsPA D] (b a d e : D),
      sat (ext e (ext d (ext a (ext b Fin.elim0)))) p) : Proof [] p := by
  have d : PA (.all (.all (.all (.all p)))) := by
    apply completeness
    intro D ops pa
    exact h D
  exact d.fresh.fresh.fresh.fresh

/-- The first argument of `LTF.I.Direct.target_iff`. -/
theorem formation : Formation independent implementation := by
  apply open_four
  intro D ops pa b a d e
  rw [sat, sat_lift, sat_sub]
  intro h
  exact shape_of_success _ h _ rfl rfl

end LTF.H
