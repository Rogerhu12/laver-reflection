import LTF.GROWTH.Small.Agree

/-! Recover original row values at every index, including arguments
outside the first period. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

def Inserted (l t k a : M) := ∀ i u v, Offset t i u v →
    cut l (add (ev C l k i) v) = ev C l a u

def Inserts (l t n : M) :=
  ∀ k a, PowDiv t k → S a = add k (P t) → ev C l a (P n) = num 0 → Inserted C l t k a

variable {C}
theorem Inserted.mul (h : Inserted C l t k a) (u : M) :
    ev C l k (mul (P t) u) = ev C l a u := by
  have q := h _ u (num 0) ⟨two_pow_pos _,add_zero _⟩
  rwa [add_zero,evSmall] at q

theorem Inserted.first (h : Inserted C l t k a) (ls : le l s) (e : S a = add k (P t)) :
    ev C l k (P t) = cut l (add k (P t)) := by
  have q := h.mul (num 1)
  rwa [mul_one,evOne C ls,e] at q

variable (C)

theorem packRecover (ls : le l s) (ms : le (add t p) s) (lead : S a = add k (P t))
    (per : ∀ x, ev C l a x = num 0 ↔ PowDiv p x)
    (law : ∀ i, le i (P (add t p)) → Morph C l (add t p) (pack C l t a) i) :
    Inserted C l t k a := by
  let R := fun x => ev C l k x = pack C l t a x
  have d : Definable R := by
    have f := packDef C l t a
    unfold R
    small_def
  have step (i : M) (h : R i) : R (S i) := by
    have q := law _ (le_of_lt (cutBound (add t p) i)) (num 1)
    rw [packPeriod C ls per,packNext C ls lead,evCongr C ms
      (cutCut (le_refl (add t p)) i) (y := i) (u := num 1) rfl,
      evOne C ms,packPeriod C ls per] at q
    unfold R at h ⊢
    rw [evStep C ls,h]
    exact (evCongr C ls rfl (cutCut (le_refl l) (S k)).symm).trans q
  intro i u v w
  have h := induction_on i d (by unfold R; rw [evZero,packZero]) step
  unfold R at h
  rw [h]
  exact packEq C w l a

theorem agreeBelow (h : Inserted C H t k a) (x : M) :
    cut H (pack C (S H) t a x) = ev C H k x := by
  obtain ⟨u,v,r⟩ := hasOffset t x
  have d := cutLink (le_of_lt (lt_succ_self H)) (packEq C r (S H) a)
  rw [evDown C (le_of_lt (lt_succ_self H))] at d
  have u := cutCancel (d.trans (h _ _ _ r).symm)
  rwa [evSmall] at u

#print axioms packRecover
end LTF.GROWTH.Small
