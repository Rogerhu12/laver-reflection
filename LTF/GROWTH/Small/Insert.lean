import LTF.GROWTH.Small.Border

/-! Low-bit insertion in the original table. The index, block width,
ambient level and projected level all belong to the PA model. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem innerOdd (tp : lt (num 0) t) (h : PowDiv t (S a)) (tl : le t l) :
    ¬ PowDiv l a := by
  intro d
  have b : lt (num 1) (P t) := by
    have v := pow_lt_pow_two tp
    rwa [pow_zero] at v
  have u := (cutLeft t (num 1) (d.down tl)).trans (smallCut b)
  exact not_lt_of_le (.inr (((cutZero ..).mpr h).symm.trans u).symm) zero_lt_one

theorem insertStep (hs : lt H s) (tp : lt (num 0) t) (room : lt (add t n) s)
    (jump : Hurdle C t n) (earlier : Inserts C H t n) (prev : Above C (S H) t n k)
    (base : PowDiv t k) (e : S a = add k (P t)) (z : ev C (S H) a (P n) = num 0) :
    Inserted C (S H) t k a := by
  have ls := succ_le_of_lt hs
  by_cases lo : le t H
  · have tl := le_trans lo (le_of_lt (lt_succ_self H))
    have multiple : PowDiv t (S a) := by rw [e]; exact plusDiv _ base
    obtain ⟨p,_,per,_⟩ := evPeriod C ls a
    have pn := powDiv_pow.mp ((per _).mp z)
    have ph := powDiv_pow.mp ((per _).mp (evHalf C hs (innerOdd tp multiple tl)
      (powDiv_pow.mpr (le_refl _))))
    have small := congrArg (cut H) z
    rw [evDown C (le_of_lt (lt_succ_self H)),smallCut (two_pow_pos _)] at small
    have h := earlier k a base e small
    have ms := le_trans (add_le_add_left pn t) (le_of_lt room)
    exact packRecover C ls ms e per (fun _ b =>
      packMorph C hs tl ms jump pn base e per (agreeBelow C h)
        (atBorder C hs lo tp base e per ph pn h prev) b)
  exact insertZero C ls room jump (base.down (succ_le_of_lt
    (Classical.byContradiction fun r => lo (le_of_not_lt r)))) e z

theorem inserts (tp : lt (num 0) t) (d : PowDiv i t) (room : lt (add t (P i)) s)
    (ls : le l s) : Inserts C l t (P i) := by
  have step := (shifted C tp d room).1
  have dr : Definable (fun m => Inserts C m t (P i)) := by
    unfold Inserts Inserted Offset
    small_def
  apply reach dr _ _ ls
  · intro k a _ e z
    exact insertZero C (zero_le _) room step (powDiv_base _) e z
  intro h r ih
  let R := fun x => ∀ k a, x = cut (S h) k → PowDiv t k → S a = add k (P t) →
    ev C (S h) a (P (P i)) = num 0 → Inserted C (S h) t k a
  have fr : Definable R := by unfold R Inserted Offset; small_def
  intro k a b e z
  refine descending (n := P (S h)) fr ?_ (le_of_lt (cutBound (S h) k)) k a rfl b e z
  intro x _ large y u eq p v w
  apply insertStep C r tp room step ih _ p v w
  intro m q bigger
  exact large _ (eq.symm ▸ bigger) (le_of_lt (cutBound (S h) m)) m q rfl

theorem addBound (tp : lt (num 0) t) (d : PowDiv i t) (room : lt (add t (P i)) s)
    (base : PowDiv t k) (e : S a = add k (P t)) :
    le (J C a (P i)) (J C k (add t (P i))) ∧
    ev C (J C a (P i)) k (P t) = cut (J C a (P i)) (add k (P t)) := by
  have u := C.table.action_bound a (P i)
  have z := (evPow C u (le_trans (le_add_left ..) (le_of_lt room)) a).mpr (le_refl _)
  have g := inserts C tp d room u k a base e z
  refine ⟨(evPow C u (le_of_lt room) k).mp ?_,g.first u e⟩
  rw [show P (add t (P i)) = mul (P t) (P (P i)) from pow_add ..,g.mul,z]

#print axioms inserts
#print axioms addBound
end LTF.GROWTH.Small
