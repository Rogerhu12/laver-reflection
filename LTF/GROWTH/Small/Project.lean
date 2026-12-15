import LTF.GROWTH.Small.Expressions

/-! A dyadic tail acts as a copy of a smaller table with its zero
placed at the end. This proves congruence in both arguments without
choosing a new table at each projection. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem absorbs (T : Table s c) (a i : M) (h : T.star a (P i) = num 0)
    (d : PowDiv i x) : T.star a x = num 0 := by
  obtain ⟨b,lo,norm⟩ := T.norm a
  obtain ⟨j,_,z,_⟩ := T.ordinary_period lo
  rw [norm] at h ⊢
  exact (z _).mpr (d.down (powDiv_pow.mp ((z _).mp h)))

theorem forget (T : Table s c) (a i : M) (h : T.star a (P i) = num 0) (x : M) :
    T.star a x = T.star a (cut i x) := by
  obtain ⟨u,v⟩ := (remCut i x).2
  have f := T.restart a _ (absorbs T a i h (x := mul (P i) u) ⟨u,rfl⟩) (cut i x)
  rw [add_comm,← v] at f
  exact f

theorem tailDrop (T : Table s c) (h : Table.Tail s a r) (x : M) :
    T.star a x = T.star a (cut r x) :=
  forget T a _ ((T.tail_zero h _).mpr (powDiv_pow.mpr (le_refl _))) x

theorem tailBase (h : Table.Tail s a r) : PowDiv r a := by
  have e : add a (P r) = P s := h
  have k : cut r (P s) = num 0 := (cutZero ..).mpr (powDiv_pow.mpr (Table.tail_bound h))
  rw [← e,cutPlus _ _ (powDiv_pow.mpr (le_refl r))] at k
  exact (cutZero ..).mp k

theorem tailRead (T : Table s c) (h : Table.Tail s a r) (x : M) :
    cut r (T.star a x) = cut r x := by
  rw [tailDrop T h x]
  rcases zero_le (cut r x) with pos|e
  · rw [T.tail_linear h _ pos (cutBound ..),cutLeft _ _ (tailBase h),smallCut (cutBound ..)]
  rw [← e,T.zero,smallCut (two_pow_pos _)]

theorem evCongr (b : le r s) (f : cut r x = cut r y) (g : cut r u = cut r v) :
    ev C r x u = ev C r y v := by
  obtain ⟨a,h⟩ := Table.tail_exists b
  unfold ev
  rw [← tailRead C.table h,← tailRead C.table h (C.table.star y v),
    C.table.ld a x u,C.table.ld a y v]
  rw [tailDrop C.table h x,tailDrop C.table h y,tailDrop C.table h u,tailDrop C.table h v,f,g]

theorem evRise (b : le r s) (x y : M) :
    ev C r x y = num 0 ∨ lt (cut r x) (ev C r x y) := by
  obtain ⟨a,h⟩ := Table.tail_exists b
  rcases zero_le (ev C r x y) with g|g
  · right
    rcases zero_le (cut r x) with pos|e
    · unfold ev at g ⊢
      have z := C.table.rise (C.table.star_lt a x) (C.table.star a y)
      rw [← C.table.ld,tailDrop C.table h x,tailDrop C.table h (C.table.star x y),
        C.table.tail_linear h _ g (cutBound ..),C.table.tail_linear h _ pos (cutBound ..)] at z
      exact cancelLt (z.resolve_left (fun f =>
        not_lt_of_le (le_add_left ..) (by rw [f]; exact g)))
    · rw [← e]
      exact g
  · exact .inl g.symm

theorem evLd (b : le r s) (x y z : M) :
    ev C r x (ev C r y z) = ev C r (ev C r x y) (ev C r x z) := by
  have k := fun a u => cutCut (le_refl r) (C.table.star a u)
  exact (evCongr C b (x := x) rfl (k y z)).trans
    ((congrArg (cut r) (C.table.ld x y z)).trans (evCongr C b (k x y).symm (k x z).symm))

#print axioms evRise
#print axioms evLd
end LTF.GROWTH.Small
