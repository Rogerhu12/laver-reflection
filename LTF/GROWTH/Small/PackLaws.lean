import LTF.GROWTH.Small.Pack

/-! The candidate map on the small table. Its value at zero and its
exact kernel suffice for descending induction. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

theorem packMul (l t a u : M) : pack C l t a (mul (P t) u) = ev C l a u := by
  have e := packEq C (t := t) (u := u) (v := num 0)
    (i := mul (P t) u) ⟨two_pow_pos _,add_zero _⟩ l a
  rwa [add_zero,smallCut (packBound ..)] at e

theorem packZero (l t a : M) : pack C l t a (num 0) = num 0 := by
  have h := packMul C l t a (num 0)
  rwa [mul_zero,evZero] at h

theorem packNext (b : le l s) (h : S a = add k (P t)) :
    pack C l t a (num 1) = cut l (S k) := by
  obtain ⟨v,q⟩ := pos_is_succ (two_pow_pos t)
  change P t = S v at q
  have z : Offset t (num 1) (num 1) v := by
    rw [Offset,mul_one,q,numeral 0,succ_add,zero_add]
    exact ⟨lt_succ_self _,rfl⟩
  have e := packEq C z l a
  rw [evOne C b,h,q,add_succ,← succ_add] at e
  have d := cutCancel e
  rwa [smallCut (packBound ..)] at d

theorem packLow (b : le l s) (d : le t l) (h : PowDiv t (S a)) (i : M) :
    cut t (pack C l t a i) = cut t i := by
  obtain ⟨u,v,w⟩ := hasOffset t i
  have eq := cutLink d (packEq C w l a)
  rw [evDown C d] at eq
  have first : le t (J C a (num 0)) := by
    apply (evPow C (le_trans d b) (zero_le _) _).mp
    rw [show P (num 0 : M) = num 1 from pow_zero _,evOne C (le_trans d b)]
    exact (cutZero ..).mpr h
  have hit := (evDiv C (a := a) (le_trans d b) u).mpr
    (le_trans first (C.table.act_mono (zero_le _)))
  apply cutCancel (z := v)
  rw [eq,hit,w.2,(cutZero t (mul (P t) u)).mpr ⟨u,rfl⟩]

theorem packNonzero (b : le l s) (d : le t l) (h : PowDiv t (S a))
    (per : ∀ x, ev C l a x = num 0 ↔ PowDiv p x) (hi : lt i (P (add t p)))
    (lo : lt (num 0) i) : lt (num 0) (pack C l t a i) := by
  apply (zero_le _).resolve_right
  intro z
  have e := packLow C b d h i
  rw [← z,smallCut (two_pow_pos _)] at e
  obtain ⟨j,q⟩ := (cutZero ..).mp e.symm
  rw [q,packMul] at z
  obtain ⟨u,r⟩ := (per _).mp z.symm
  exact no_early_multiple lo hi ⟨u,by rw [q,r,show P (add t p) = mul (P t) (P p) from pow_add ..,mul_assoc]⟩

theorem packStep (h : ¬ PowDiv t i) (l a : M) :
    pack C l t a (S i) = cut l (S (pack C l t a i)) := by
  obtain ⟨j,v,b,e⟩ := hasOffset t i
  rcases zero_or_succ v with rfl|⟨u,rfl⟩
  · rw [add_zero] at e
    exact (h ⟨j,e⟩).elim
  have f := packEq C (t := t) (i := i) (u := j) (v := S u) ⟨b,e⟩ l a
  have g := packEq C (t := t) (i := S i) (u := j) (v := u)
    ⟨lt_trans (lt_succ_self u) b,by rw [succ_add,← add_succ,e]⟩ l a
  rw [add_succ,← succ_add] at f
  have q := cutCancel (g.trans f.symm)
  rwa [smallCut (packBound ..)] at q

#print axioms packNonzero
end LTF.GROWTH.Small
