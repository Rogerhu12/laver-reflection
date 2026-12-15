import LTF.GROWTH.Small.Maximal

/-! The maximal initial block implies the square growth estimate.
A crossing of its upper boundary transports the same estimate back. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem maxLeap (room : lt (mul n n) s) (p : lt (add t n) s)
    (pos : lt (num 0) n) (e : add (cut (add t n) (S a)) (P t) = P (add t n)) :
    Leap C n t a := by
  obtain ⟨h,g⟩ := secondLower C (lt_add_of_pos_right t pos) p e
  rcases C.table.action_bound a n with v|v
  · have lower := totalGap C h g v
    have weak := le_trans (le_add_left ..) lower
    refine ⟨weak,fun pred => weak.resolve_right ?_⟩
    intro eq
    have zero : t = num 0 := by
      apply le_antisymm _ (zero_le _)
      apply le_of_not_lt
      intro b
      exact not_lt_of_le (le_trans lower (.inr eq.symm)) (lt_add_of_pos_left b _)
    rw [zero] at h g pred
    exact not_lt_of_le (pred.resolve_left (fun k => k rfl)) (noHighBits C h g v eq.symm)
  have top : J C a n = s := v
  rw [Leap,top]
  exact ⟨le_of_lt room,fun _ => room⟩

theorem backward (gap : le (J C b n) (J C a n))
    (keep : t = num 0 → le (cut (mul n n) a) (cut (mul n n) b))
    (step : Leap C n t b) : Leap C n t a := by
  refine ⟨le_trans step.1 gap,fun h => lt_of_lt_of_le (step.2 ?_) gap⟩
  rcases h with h|h
  · exact .inl h
  by_cases e : t = num 0
  · exact .inr (le_trans h (keep e))
  exact .inl e

theorem addAny (d : PowDiv i t) (room : lt (add t (P i)) s)
    (base : PowDiv t k) (e : S a = add k (P t)) :
    le (J C a (P i)) (J C k (add t (P i))) ∧
    ev C (J C a (P i)) k (P t) = cut (J C a (P i)) (add k (P t)) := by
  rcases zero_le t with pos|v
  · exact addBound C pos d room base e
  rw [← v,show P (num 0 : M) = num 1 from pow_zero _] at e ⊢
  have f : a = k := succ_inj (show S a = S k from e)
  rw [f,zero_add]
  exact ⟨le_refl _,evOne C (C.table.action_bound ..) _⟩

#print axioms maxLeap
end LTF.GROWTH.Small
