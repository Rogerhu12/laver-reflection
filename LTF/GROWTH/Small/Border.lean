import LTF.GROWTH.Small.Boundary

/-! The boundary calculation uses the insertion formula only
one level down and at a larger row on the same level. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

def Above (l t n k : M) := ∀ y z, lt (cut l k) (cut l y) →
  PowDiv t y → S z = add y (P t) → ev C l z (P n) = num 0 → Inserted C l t y z

theorem outputBound (hs : lt H s) (h : Inserted C H t k a)
    (e : S a = add k (P t))
    (ad : S y = ev C (S H) (ev C (S H) a w) (S k))
    (g : lt (num 0) (ev C (S H) a w))
    (z : S u = add y (P t)) (f : Inserted C (S H) t y u) :
    ev C (S H) (ev C (S H) a w) (S k) = pack C (S H) t a (S (mul (P t) w)) := by
  let x := ev C (S H) a w
  let b := succ_le_of_lt hs
  have cmp : cut (S H) (S y) = ev C (S H) x (S k) :=
    (congrArg (cut (S H)) ad).trans (evSmall ..)
  have d := evCompose C b cmp (P t)
  have e' := evReplaceHalf C hs g (evBound ..)
    ((evDown C (le_of_lt (lt_succ_self H)) k (P t)).trans
      (h.first (le_of_lt hs) e))
  rw [f.first b z,e',← e,← evStep C b a w] at d
  obtain ⟨v,q⟩ := pos_is_succ (two_pow_pos t)
  have target := packBoundary C q.symm (S H) a w
  have r : cut (S H) (add (ev C (S H) x (S k)) v) =
      cut (S H) (add (pack C (S H) t a (S (mul (P t) w))) v) := by
    rw [target,← show S y = ev C (S H) x (S k) from ad,succ_add,← add_succ,← q]
    exact d
  have m := cutCancel r
  rwa [evSmall,smallCut (packBound ..)] at m

theorem markAbove (tH : le t l) (base : PowDiv t k) (e : S a = add k (P t)) :
    le (cut l k) (cut l a) := by
  obtain ⟨v,hv⟩ := pos_is_succ (two_pow_pos t)
  change P t = S v at hv
  have kv : a = add k v := succ_inj (by rw [e,hv,add_succ])
  have m : PowDiv t (cut l k) := (cutEven tH).mpr base
  have bound : lt (add (cut l k) v) (P l) := by
    obtain ⟨j,g⟩ := m
    obtain ⟨b,r⟩ := pow_multiple tH
    change P l = mul (P t) b at r
    change cut l k = mul (P t) j at g
    have low := cutBound l k
    rw [g,r] at low
    have jb : lt j b := by
      apply Classical.byContradiction
      intro bad
      exact not_lt_of_le (mul_le_mul_left (le_of_not_lt bad) _) low
    rw [g,r]
    have lowV : lt v (P t) := by rw [hv]; exact lt_succ_self _
    exact lt_of_lt_of_le (add_lt_add_left lowV _)
      (by rw [← mul_succ]; exact mul_le_mul_left (succ_le_of_lt jb) _)
  rw [kv,cutEqLeft (cutCut (le_refl l) k).symm v,smallCut bound]
  exact le_add_right ..

theorem atBorder (hs : lt H s) (tl : le t H) (tp : lt (num 0) t)
    (base : PowDiv t k) (e : S a = add k (P t))
    (per : ∀ x, ev C (S H) a x = num 0 ↔ PowDiv p x)
    (ph : le p H) (pn : le p n)
    (h : Inserted C H t k a) (prev : Above C (S H) t n k) :
    Boundary C (S H) t a k p := by
  intro w lo hi
  let x := ev C (S H) a w
  have nz : lt (num 0) x := (zero_le _).resolve_right fun z =>
    no_early_multiple lo hi ((per _).mp z.symm)
  have ls := succ_le_of_lt hs
  have tH := le_trans tl (le_of_lt (lt_succ_self H))
  have multiple : PowDiv t (S a) := by rw [e]; exact plusDiv _ base
  have fx := evMultiple C ls tH multiple w
  obtain ⟨y,ad,small,xy,divide⟩ := nextBase C ls tH tp base fx nz (evBound ..)
  obtain ⟨u,z⟩ := pos_is_succ (lt_of_le_of_lt (zero_le y) (lt_add_of_pos_right y (two_pow_pos t)))
  have pz := nextPeriod C hs ph (lowerNext C hs h ad
    (Classical.choose_spec (pos_is_succ (two_pow_pos t))).symm z.symm)
    ((per _).mpr (powDiv_pow.mpr (le_refl _))) lo hi
  have ay : lt (cut (S H) a) x :=
    (evRise C ls a w).resolve_left (fun h => lt_irrefl _ (h ▸ nz))
  have ka := markAbove tH base e
  have ky := lt_of_lt_of_le (lt_of_le_of_lt ka ay) xy
  have next := prev y u (by rw [smallCut small]; exact ky) divide z.symm
    ((evReplace C ls pz ((cutZero ..).mpr (powDiv_pow.mpr pn) |>.trans
      (smallCut (two_pow_pos p)).symm)).trans (evZero ..))
  exact outputBound C hs h e ad nz z.symm next

#print axioms atBorder
end LTF.GROWTH.Small
