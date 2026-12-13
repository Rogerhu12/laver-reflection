import LTF.B.Predicate
import LTF.B.HeadModel

/-! Induction over the bounded Horn closure in an arbitrary PA model.
The bound restricts the head. Both premises can be outside its interval. -/
namespace LTF.B.Recode
open Laver.Arith (Term Form)
open LTF.A.Model
open Internal
variable {M : Type} [Ops M] {n w : Nat}

theorem satBlockEx (ρ : Fin n → M) (p : Form (n+w))
    (h : sat ρ (Internal.bind true n w p)) :
    ∃ v : Fin w → M, sat (A.Model.join ρ v) p := by
  induction w with
  | zero => exact ⟨Fin.elim0,h⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (.ex p) h
    obtain ⟨a,ha⟩ := (sat_ex ..).mp hv
    exact ⟨ext a v,ha⟩

theorem satBlockAll (ρ : Fin n → M) (p : Form (n+w))
    (h : ∀ v : Fin w → M, sat (A.Model.join ρ v) p) :
    sat ρ (Internal.bind false n w p) := by
  induction w with
  | zero => exact h Fin.elim0
  | succ k ih =>
    refine ih (.all p) ?_
    intro v a
    exact h (ext a v)

theorem valUp (ρ : Fin n → M) (v : Fin w → M) (t : Term n) :
    val (A.Model.join ρ v) (upN w t) = val ρ t := by
  induction w with
  | zero => rfl
  | succ k ih => rw [upN,A.Model.join,val_lift,ih]

theorem valSlots (ρ : Fin n → M) (v : Fin w → M) :
    (fun j => val (A.Model.join ρ v) (slots n w j)) = v := by
  induction w with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · let u : Fin k → M := fun i => v i.succ
      change val (ext (v 0) (A.Model.join ρ u)) (slots n k i).lift = v i.succ
      rw [val_lift]
      exact congrFun (ih u) i

def StableOn (P : M → Prop) (C : Clause) :=
  ∀ σ : Fin C.arity → M, P (val σ C.lhs) → P (val σ C.rhs) → P (val σ C.head)

variable [IsPA M]

private theorem satRules {P : M → Prop} (ρ : Fin n → M) (s x : Term n)
    (read : ∀ i, A.Model.bit (val ρ s) i → P i)
    (write : P (val ρ x) → A.Model.bit (val ρ s) (val ρ x))
    (cs : List Clause) (ok : ∀ C ∈ cs, StableOn P C) : sat ρ (Horn.rules s x cs) := by
  induction cs with
  | nil => exact Eq.refl (val ρ x)
  | cons C cs ih =>
    rw [Horn.rules,sat_and]
    refine ⟨?_,ih (fun D h => ok D (.tail _ h))⟩
    unfold Horn.clause
    refine satBlockAll (w := C.arity) ρ _ ?_
    intro σ
    simp only [Horn.action,sat,HeadCheck.satBit,val_sub,valUp,valSlots]
    intro e l r
    apply write
    rw [e]
    exact ok C (.head _) σ (read _ l) (read _ r)

/-- Test the force condition on the bounded restriction of P. Global
elimination for this table gives P on both actual premise codes. -/
theorem hornElim {P : M → Prop} (hP : Definable P) (zero : P (num 0))
    {cs : List Clause} (ok : ∀ C ∈ cs, StableOn P C)
    (ρ : Fin n → M) (a : Term n) (h : sat ρ (Horn.prov cs a)) : P (val ρ a) := by
  rw [Horn.prov,sat_ex] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨s,write,read⟩ := HeadCheck.table hP (S b)
  rw [Horn.force,sat] at hb
  have hs := hb s
  rw [sat,HeadCheck.satBit,val_lift,val_lift] at hs
  apply read (val ρ a)
  apply hs
  rw [Horn.closed,sat_and,HeadCheck.satBit]
  refine ⟨write (num 0) (zero_lt_succ b) zero,?_⟩
  intro x hx
  have lexb := HeadCheck.satLe _ _ _ hx
  rw [val_lift,val_lift] at lexb
  exact satRules (ext x (ext s (ext b ρ))) (.var 1) (.var 0) read
    (write x (lt_succ.mpr lexb)) cs ok

end LTF.B.Recode
