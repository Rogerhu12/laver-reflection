import LTF.TOP3.FiberProjection

/-! T3-R. Extensionality of codes with an arbitrary internal number of
bits. This turns digit transport into injectivity and pointwise fixing
of codes, even at nonstandard cuts. -/
namespace LTF.TOP3.Trial.Binary
open Laver.Arith LTF.A.Model
open LTF.D.Internal (two valueF dividesF valueExists)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C)
open LTF.E.Coded.PAQuery (Digit Entry Act sat_entry sat_action dpAct dpEntry)

variable {M : Type} [Ops M] [IsPA M] {s c t a b x y i j z w u v k l : M}


theorem onlyZero (b : lt x (pow (num 2) (num 0))) : x = num 0 := by
  rw [pow_zero,numeral 0] at b
  exact (lt_succ.mp b).resolve_left (not_lt_of_le (zero_le _))

private theorem highPart (b : lt x (pow (num 2) (S i))) (p : bit x i) :
    ∃ u, Rem i x u ∧ x = add (pow (num 2) i) u := by
  have h : ∃ u, x = add (pow (num 2) i) u := by
    rcases (digitBound b).mp p with l|eq
    · obtain ⟨t,e⟩ := lt_iff_add.mp l
      exact ⟨S t,e⟩
    · exact ⟨num 0,eq.symm.trans (add_zero _).symm⟩
  obtain ⟨u,rfl⟩ := h
  refine ⟨u,⟨?_,num 1,by rw [mul_one,add_comm]⟩,rfl⟩
  rw [two_pow_succ] at b
  apply Classical.byContradiction
  intro hn
  exact not_lt_of_le (add_le_add_left (le_of_not_lt hn) _) b

theorem digits (b : lt x (pow (num 2) i)) (d : lt y (pow (num 2) i))
    (h : ∀ j, lt j i → (bit x j ↔ bit y j)) : x = y := by
  let P := fun n : M => ∀ u v : M, lt u (pow (num 2) n) → lt v (pow (num 2) n) →
    (∀ j, lt j n → (bit u j ↔ bit v j)) → u = v
  have db : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  have dp : Definable P := by
    unfold P
    definable
  have k : P i := by
    apply induction_on i dp
    · exact fun _ _ p q _ => (onlyZero p).trans (onlyZero q).symm
    intro n ih u v p q e
    have eq := e n (lt_succ_self _)
    by_cases t : bit u n
    · obtain ⟨u',r,hu⟩ := highPart p t
      obtain ⟨v',s,hv⟩ := highPart q (eq.mp t)
      have a : u' = v' := ih _ _ r.1 s.1 fun j l =>
        (r.keeps l).symm.trans ((e j (lt_trans l (lt_succ_self _))).trans (s.keeps l))
      rw [hu,hv,a]
    have a : lt u (pow (num 2) n) := by
      apply Classical.byContradiction
      exact fun h => t ((digitBound p).mpr (le_of_not_lt h))
    have c : lt v (pow (num 2) n) := by
      apply Classical.byContradiction
      exact fun h => t (eq.mpr ((digitBound q).mpr (le_of_not_lt h)))
    exact ih u v a c fun j l => e j (lt_trans l (lt_succ_self _))
  exact k x y b d h

theorem fixed (h : Table s c) (ha : lt a (pow (num 2) s))
    (f : ∀ j, lt j i → Act s c a j j) (b : lt x (pow (num 2) i)) (m : le i s)
    (e : Entry s c a x z) (r : Rem i z u) : u = x := by
  apply digits r.1 b
  intro j l
  exact (r.keeps l).symm.trans (bitTransport h ha
    (lt_of_lt_of_le b (pow_le_pow_two m)) (f j l) e).symm

theorem inject (h : Table s c) (ha : lt a (pow (num 2) s))
    (f : Act s c a i j) (b : lt x (pow (num 2) i)) (d : lt y (pow (num 2) i))
    (e : Entry s c a x z) (k : Entry s c a y w)
    (r : Rem j z u) (q : Rem j w u) : x = y := by
  apply digits b d
  intro n l
  obtain ⟨v,nv,t⟩ := lowerAct h ha l f
  have m := pow_le_pow_two (le_of_lt f.1)
  exact (bitTransport h ha (lt_of_lt_of_le b m) nv e).trans
    ((r.keeps t).trans ((q.keeps t).symm.trans
      (bitTransport h ha (lt_of_lt_of_le d m) nv k).symm))

#print axioms fixed
#print axioms inject
end LTF.TOP3.Trial.Binary
