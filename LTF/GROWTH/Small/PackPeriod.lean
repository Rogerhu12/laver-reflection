import LTF.GROWTH.Small.PackLaws

/-! The proposed image is independent of the number of complete
periods. At a boundary its offset is exactly one less than D. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

theorem packPlus (b : le l s) (per : ∀ x, ev C l a x = num 0 ↔ PowDiv p x)
    (z : PowDiv (add t p) x) (i : M) :
    pack C l t a (add i x) = pack C l t a i := by
  obtain ⟨q,rfl⟩ := z
  obtain ⟨u,v,g⟩ := hasOffset t i
  let m := mul (P p) q
  have j : Offset t (add i (mul (P (add t p)) q)) (add m u) v := by
    refine ⟨g.1,?_⟩
    rw [add_comm i,add_assoc,g.2,mul_add,show P (add t p) = mul (P t) (P p) from pow_add ..,
      mul_assoc]
  have z := evRestart C b ((per m).mpr ⟨q,rfl⟩) u
  have r := cutCancel ((packEq C j l a).trans (z.trans (packEq C g l a).symm))
  rwa [smallCut (packBound ..),smallCut (packBound ..)] at r

theorem packPeriod (b : le l s) (per : ∀ x, ev C l a x = num 0 ↔ PowDiv p x)
    (t i : M) : pack C l t a (cut (add t p) i) = pack C l t a i := by
  obtain ⟨q,h⟩ := (remCut (add t p) i).2
  exact (packPlus C b per (x := mul (P (add t p)) q)
    (t := t) ⟨q,rfl⟩ (cut (add t p) i)).symm.trans (congrArg (pack C l t a) h.symm)

theorem packBoundary (q : S v = P t) (l a w : M) :
    cut l (add (pack C l t a (S (mul (P t) w))) v) = ev C l a (S w) := by
  apply packEq
  refine ⟨by rw [← q]; exact lt_succ_self _,?_⟩
  rw [succ_add,← add_succ,q,mul_succ]

theorem evAtHalf (b : lt H s) (h : lt p (S H)) (zero : ev C H a (P p) = num 0) :
    ev C (S H) a (P (S p)) = num 0 := by
  have ps := le_trans (lt_succ.mp h) (le_of_lt b)
  have lo := (evPow C (le_of_lt b) ps a).mp zero
  apply (evPow C (succ_le_of_lt b) (succ_le_of_lt (lt_of_le_of_lt (lt_succ.mp h) b)) _).mpr
  rcases C.table.action_bound a p with g|g
  · exact le_trans (succMono lo) (succ_le_of_lt (C.table.act_strict g (lt_succ_self _)))
  exact le_trans (succ_le_of_lt b)
    (le_trans (.inr g.symm) (C.table.act_mono (le_of_lt (lt_succ_self _))))

#print axioms packPeriod
end LTF.GROWTH.Small
