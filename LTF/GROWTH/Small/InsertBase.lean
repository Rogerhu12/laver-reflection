import LTF.GROWTH.Small.Recover

/-! Inserting into a projected zero row uses the translation theorem.
There is no assumption on the true period outside that projection. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem shifted (b : lt (num 0) t) (d : PowDiv e t) (room : lt (add t (P e)) s) :
    Hurdle C t (P e) ∧ Stretch C t (P e) := by
  obtain ⟨u,q,v⟩ := stripDiv d b
  exact shift C t e u q v room

theorem alignedTranslation (room : lt (add t n) s) (f : Hurdle C t n)
    (e : S a = P t) (ls : le l (add t n)) (i : M) :
    ev C l a i = cut l (mul (P t) i) := by
  have td := le_of_lt room
  have b := le_trans ls td
  have z := (evPow C b (le_trans (le_add_left ..) td) a).mpr
    (le_trans ls (.inr (stretch C room f a e _ (le_refl n)).symm))
  have p := le_trans ls (le_of_lt (lt_succ_self _))
  have u : ev C l a (cut n i) = cut l (mul (P t) (cut n i)) :=
    cutLink p (translation C room f e (le_of_lt (cutBound n i)))
  rw [evForget C b z i,u]
  obtain ⟨q,g⟩ := (remCut n i).2
  have w : mul (P t) i = add (mul (P t) (cut n i)) (mul (P (add t n)) q) := by
    rw [congrArg (mul (P t)) g,mul_add,show P (add t n) = mul (P t) (P n) from pow_add ..,mul_assoc]
  exact (congrArg (cut l) w |>.trans (cutPlus l _ (PowDiv.down (r := add t n) ⟨q,rfl⟩ ls))).symm

theorem insertZero (ls : le l s) (room : lt (add t n) s) (f : Hurdle C t n)
    (vanish : PowDiv l k) (e : S a = add k (P t)) (z : ev C l a (P n) = num 0) :
    Inserted C l t k a := by
  obtain ⟨v,g⟩ := pos_is_succ (two_pow_pos t)
  change P t = S v at g
  have e' : cut l a = cut l v := by
    apply cutCancel (z := num 1)
    change cut l (S a) = cut l (S v)
    rw [e,cutLeft _ _ vanish,g]
  have tr (x : M) : ev C l a x = ev C l v x := evCongr C ls e' rfl
  rw [tr] at z
  have d := (evPow C ls (le_trans (le_add_left ..) (le_of_lt room)) v).mp z
  rw [stretch C room f v g.symm n (le_refl _)] at d
  intro i u w h
  rw [evFix C ls vanish,cutEqLeft (cutCut (le_refl l) i) w,h.2,tr,
    alignedTranslation C room f g.symm d]

theorem insertNone (_ls : le l s) : Inserts C l (num 0) n := by
  intro k a _ e _ i u v h
  obtain ⟨r,b⟩ := h
  rw [show P (num 0 : M) = num 1 from pow_zero _,one_mul] at b
  rw [show P (num 0 : M) = num 1 from pow_zero _] at r e
  rw [numeral 0] at r
  have h := (lt_succ.mp r).resolve_left (not_lt_zero _)
  have q : a = k := succ_inj (show S a = S k from e)
  rw [h,add_zero] at b
  rw [h,add_zero,evSmall,b,q]

#print axioms insertZero
end LTF.GROWTH.Small
