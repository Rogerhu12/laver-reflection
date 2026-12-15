import LTF.GROWTH.Small.Recur
import LTF.GROWTH.Small.Hurdle

/-! Under the boundary equations, the translation estimate settles
all intervening rows of the proposed embedding. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

def Boundary (l t a k p : M) :=
  ∀ w, lt (num 0) w → lt w (P p) →
    ev C l (ev C l a w) (S k) = pack C l t a (S (mul (P t) w))

theorem innerStep (ls : le l s) (ms : le (add t p) s)
    (jump : Hurdle C t n) (pn : le p n) (base : PowDiv t k) (low : lt i (P (add t p)))
    (z : Morph C l (add t p) (pack C l t a) (num 0))
    (large : Later C l (add t p) (pack C l t a) i)
    (sparse : ¬ PowDiv t i) :
    ev C l (pack C l t a i) (S k) = pack C l t a (S i) := by
  have f := fromSucc C ls ms (packDef C l t a) low (packZero ..) z large (packStep C sparse l a) k
  have g : ev C (add t p) i k = num 0 := by
    apply (evDiv C ms k).mpr
    exact le_trans (add_le_add_left pn t) (le_trans (jump i sparse).1
      (C.table.act_mono ((val2_spec (le_trans (le_add_right ..) ms) k).mpr base)))
  rw [g,packZero] at f
  exact (evRestart C ls f (num 1)).trans ((evOne C ls _).trans (packStep C sparse l a).symm)

theorem morphZero (ls : le l s) (ms : le (add t p) s)
    (per : ∀ x, ev C l a x = num 0 ↔ PowDiv p x) :
    Morph C l (add t p) (pack C l t a) (num 0) := by
  intro j
  rw [packZero,evUnit C ls,evUnit C ms,smallCut (packBound ..),packPeriod C ls per]

theorem packMorph (hs : lt H s) (tl : le t (S H)) (ms : le (add t p) s)
    (jump : Hurdle C t n) (pn : le p n) (base : PowDiv t k)
    (lead : S a = add k (P t)) (per : ∀ x, ev C (S H) a x = num 0 ↔ PowDiv p x)
    (agree : ∀ j, cut H (pack C (S H) t a j) = ev C H k j)
    (boundary : Boundary C (S H) t a k p)
    (lo : le i (P (add t p))) :
    Morph C (S H) (add t p) (pack C (S H) t a) i := by
  have ls := succ_le_of_lt hs
  have z := morphZero C ls ms per
  have d : Definable (Morph C (S H) (add t p) (pack C (S H) t a)) := by
    have f := packDef C (S H) t a
    unfold Definable Morph
    small_def
  apply descending d _ lo
  intro x l later
  rcases l with low|rfl
  · rcases zero_le x with pos|e
    · have multiple : PowDiv t (S a) := by rw [lead]; exact plusDiv _ base
      have nz := packNonzero C ls tl multiple per low pos
      apply fromGenerator C hs ms (packDef ..) low (packZero ..) z later nz (packBound ..) agree
      by_cases h : PowDiv t x
      · obtain ⟨w,rfl⟩ := h
        have wpos : lt (num 0) w := by
          rcases zero_le w with r|r
          · exact r
          rw [← r,mul_zero] at pos
          exact (lt_irrefl _ pos).elim
        have wlow : lt w (P p) := by
          apply Classical.byContradiction
          intro bad
          rw [show P (add t p) = mul (P t) (P p) from pow_add ..] at low
          exact not_lt_of_le (mul_le_mul_left (le_of_not_lt bad) _) low
        rw [packMul]
        exact boundary w wpos wlow
      exact innerStep C ls ms jump pn base low z later h
    rw [← e]
    exact z
  intro j
  have vanish := packPeriod C ls per t (P (add t p))
  rw [(cutZero ..).mpr (powDiv_pow.mpr (le_refl _)),packZero] at vanish
  rw [← vanish,evUnit C ls,smallCut (packBound ..),evFix C ms
    (powDiv_pow.mpr (le_refl _)),packPeriod C ls per]

#print axioms packMorph
end LTF.GROWTH.Small
