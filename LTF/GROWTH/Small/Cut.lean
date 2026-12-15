import LTF.GROWTH.Small.MapTable
import LTF.GROWTH.Small.Induction

/-! Binary projection and divisibility inside PA. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}

abbrev P (u : M) := pow (num 2) u

theorem powerStep (u : M) : P (S u) = add (P u) (P u) := two_pow_succ _

theorem scaleCapacity (h : le (num 32) (P i)) : le (mul (P i) (P i)) (P (P i)) := by
  have p := two_pow_pos i
  exact le_trans (le_mul_of_pos_right _ p) (le_trans (le_mul_of_pos_right _ p)
    (le_trans (le_mul_of_pos_right _ zero_lt_two) (Scale.capacity h)))

theorem smallCut (h : lt x (P r)) : cut r x = x :=
  cutIff.mpr (Checked.Rem.small h)

theorem cutBound (r x : M) : lt (cut r x) (P r) := (remCut r x).1

theorem cutLow (r x : M) : le (cut r x) x := by
  obtain ⟨q,e⟩ := (remCut r x).2
  exact le_trans (le_add_right (cut r x) _) (.inr e.symm)

theorem cutZero (r x : M) : cut r x = num 0 ↔ PowDiv r x := by
  simp only [cutIff,Checked.Rem,zero_add]
  exact and_iff_right (two_pow_pos r)

theorem cutPlus (r x : M) (h : PowDiv r y) : cut r (add x y) = cut r x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := (remCut r x).2
  exact cutIff.mpr ⟨cutBound ..,add v u,by rw [mul_add,← add_assoc,← hv,hu]⟩

theorem cutLeft (r y : M) (h : PowDiv r x) : cut r (add x y) = cut r y := by
  rw [add_comm,cutPlus _ _ h]

theorem cutCut (h : le r t) (x : M) : cut r (cut t x) = cut r x := by
  obtain ⟨u,hu⟩ := (remCut t x).2
  exact (cutPlus r (cut t x) (PowDiv.down (r := t) ⟨u,rfl⟩ h)).symm.trans
    (congrArg (cut r) hu.symm)

theorem cutDown (h : le r t) (e : cut t x = cut t y) : cut r x = cut r y := by
  rw [← cutCut h x,← cutCut h y,e]

theorem cutLink (h : le r t) (e : cut t x = y) : cut r x = cut r y :=
  (cutCut h x).symm.trans (congrArg (cut r) e)

theorem cutEqLeft (e : cut r x = cut r y) (z : M) :
    cut r (add x z) = cut r (add y z) := by
  have a (x : M) : cut r (add x z) = cut r (add (cut r x) z) := by
    obtain ⟨u,w⟩ := (remCut r x).2
    rw [add_comm x z,add_comm (cut r x) z,congrArg (add z) w,← add_assoc]
    exact cutPlus _ _ ⟨u,rfl⟩
  rw [a x,a y,e]

theorem cutEqRight (e : cut r x = cut r y) (z : M) :
    cut r (add z x) = cut r (add z y) := by
  rw [add_comm z x,add_comm z y,cutEqLeft e]

theorem cutAdd (e : cut r x = cut r y) (f : cut r u = cut r v) :
    cut r (add x u) = cut r (add y v) := (cutEqLeft e u).trans (cutEqRight f y)

theorem cutCancel (e : cut r (add x z) = cut r (add y z)) : cut r x = cut r y := by
  obtain ⟨w,v⟩ := difference (le_of_lt (cutBound r z))
  have f : PowDiv r (add z w) := by
    apply (cutZero ..).mp
    rw [cutEqLeft (cutCut (le_refl r) z).symm w,← v]
    exact (cutZero ..).mpr (powDiv_pow.mpr (le_refl _))
  have g := cutEqLeft e w
  rw [add_assoc,add_assoc,cutPlus _ _ f,cutPlus _ _ f] at g
  exact g

theorem lowPart (h : lt x (P (S r))) :
    x = cut r x ∨ x = add (cut r x) (P r) := by
  rcases lt_trichotomy x (P r) with t|t|t
  · exact .inl (smallCut t).symm
  · exact .inr (by rw [t,(cutZero ..).mpr (powDiv_pow.mpr (le_refl _)),zero_add])
  obtain ⟨y,u⟩ := difference (le_of_lt t)
  rw [u,powerStep] at h
  refine .inr ?_
  rw [u,cutLeft _ _ (powDiv_pow.mpr (le_refl _)),smallCut (cancelLt h),add_comm]

theorem cutLower (h : lt (cut t x) (P r)) (a : le r t) : cut t x = cut r x :=
  (smallCut h).symm.trans (cutCut a x)

theorem cutDouble (r x : M) :
    cut (S r) x = cut r x ∨ cut (S r) x = add (cut r x) (P r) := by
  have b := lowPart (cutBound (S r) x)
  rwa [cutCut (le_of_lt (lt_succ_self _))] at b

theorem cutThin (h : le r t) (x : M) : le (cut r x) (cut t x) := by
  rw [← cutCut h x]
  exact cutLow _ _

theorem cutEven (h : le r t) : PowDiv r (cut t x) ↔ PowDiv r x := by
  rw [← cutZero,← cutZero,cutCut h]

#print axioms cutCut
#print axioms cutCancel
end LTF.GROWTH.Small
