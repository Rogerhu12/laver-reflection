import LTF.LA34.Valuation

/-! Give an entire diagram its own assignment codes. The new length
depends on the old code, so even lists differing only in their trailing
defaults remain distinct. All indices and bounds are internal to PA. -/
namespace LTF.LA34
open LTF.A.Model

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def padCap (N E : M) := cap (S (add N E)) (pair E (num 1))

def Pad (N e v : M) : Prop :=
  lt v (padCap N e) ∧ Drops v (S (add N e)) (num 0) ∧
    ∀ j, lt j (S (add N e)) → ∃ x, Gets v j x ∧ Value e j x

set_option maxHeartbeats 10000000 in
theorem pad_def (N : M) : Definable₂ (Pad N) := by
  unfold Definable₂ Pad padCap cap Value Gets Drops DropClosed mark bit pair S
  definable

variable [IsPA M]

theorem Pad.bound {N e v E : M} (h : Pad N e v) (he : lt e E) : lt v (padCap N E) := by
  have ep : lt (pair e (num 1)) (pair E (num 1)) :=
    mul_lt_mul_of_pos_right (pow_lt_pow_two he) (zero_lt_succ _)
  apply lt_of_lt_of_le h.1
  unfold padCap cap
  apply pow_le_pow_two
  exact le_trans (mul_le_mul_right (le_of_lt (succ_lt_succ ep)) (S (add N e)))
    (mul_le_mul_left (le_of_lt (succ_lt_succ (add_lt_add_left he N))) (S (pair E (num 1))))

theorem Pad.large {N e v : M} (h : Pad N e v) : lt N v :=
  lt_of_lt_of_le (lt_succ.mpr (le_add_right _ _)) (lt_succ.mp h.2.1.1)

/-- Distinct original codes request distinct final positions in the copy. -/
theorem Pad.source {N e f v : M} (h : Pad N e v) (g : Pad N f v) : e = f := by
  have bound {a b : M} (p : Pad N a v) (q : Pad N b v) : le (S (add N b)) (S (add N a)) := by
    apply le_of_not_lt
    intro lt'
    obtain ⟨x,⟨y,_,d⟩,_⟩ := q.2.2 _ lt'
    have pos := pair_pos x y
    rw [drops_unique d p.2.1] at pos
    exact lt_irrefl _ pos
  exact add_left_cancel (succ_inj (le_antisymm (bound g h) (bound h g)))

private theorem ended {v n j x : M} (d : Drops v n (num 0)) (g : Gets v j x) :
    lt j n := by
  obtain ⟨y,_,q⟩ := g
  have f := drops_def v
  have go : ¬ lt j n → ∀ a b, ¬ Drops v j (pair a b) := by
    apply induction_on (P := fun k : M => ¬ lt k n → ∀ a b, ¬ Drops v k (pair a b))
      j (by unfold pair S; definable)
    · intro hn a b h
      have e := le_antisymm (le_of_not_lt hn) (zero_le n)
      rw [e] at d
      have p := pair_pos a b
      rw [drops_unique h d] at p
      exact lt_irrefl _ p
    · intro k ih hn a b h
      rcases (le_of_not_lt hn) with hlt|eq
      · obtain ⟨w,_,_,_,_,g⟩ := drops_pair.mp h
        exact ih (not_lt_of_le (lt_succ.mp hlt)) w _ g
      · rw [eq] at d
        have p := pair_pos a b
        rw [drops_unique h d] at p
        exact lt_irrefl _ p
  exact Classical.byContradiction (fun ng => go ng _ _ q)

theorem Pad.value {N e v : M} (h : Pad N e v) (j x : M) :
    Value v j x ↔ Value e j x := by
  suffices t : ∃ y, Value v j y ∧ Value e j y by
    obtain ⟨y,a,b⟩ := t
    constructor
    · intro u
      rw [value_unique u a]
      exact b
    · intro u
      rw [value_unique u b]
      exact a
  by_cases hj : lt j (S (add N e))
  · obtain ⟨y,g,r⟩ := h.2.2 _ hj
    exact ⟨y,Or.inl g,r⟩
  have ej : lt e j := lt_of_lt_of_le (lt_succ.mpr (le_add_left N e)) (le_of_not_lt hj)
  refine ⟨num 1,Or.inr ⟨fun ⟨_,g⟩ => hj (ended h.2.1 g),rfl⟩,Or.inr ⟨?_,rfl⟩⟩
  rintro ⟨y,z,_,g⟩
  exact not_lt_of_le (lt_succ.mp g.1) ej

/-- Transport an update at both ends. -/
theorem Pad.update {N e v f w i x : M} (h : Pad N e v) (g : Pad N f w)
    (u : Update e i x f) : Update v i x w :=
  ⟨(g.value _ _).mpr u.1,fun j ne y hy =>
    (g.value _ _).mpr (u.2 j ne y ((h.value j y).mp hy))⟩

private theorem extend_cap {B k x v : M} (hx : lt x B) (hv : lt v (cap k B)) :
    lt (pair x v) (cap (S k) B) := by
  have eq : cap (S k) B = mul (pow (num 2) B) (mul (num 2) (cap k B)) := by
    unfold cap
    rw [mul_succ,add_comm _ (S B),pow_add,pow_succ,mul_assoc]
  rw [eq]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_two hx)
    (zero_lt_succ (mul (num 2) v)))
    (mul_le_mul_left (succ_le_of_lt (mul_lt_mul_of_pos_left hv zero_lt_two)) _)

/- Repack from an arbitrary offset. Keeping the terminal suffix as
well as the observations is essential for decoding the source. -/
set_option maxHeartbeats 5000000 in
theorem pad_exists (N e : M) : ∃ v, Pad N e v := by
  let B := pair e (num 1)
  have small := box_root (lt_succ_self e) (fst_lt_pair e (num 1))
  let R := fun k : M => ∀ i, ∃ v, lt v (cap k B) ∧ Drops v k (num 0) ∧
    ∀ j, lt j k → ∃ x, Gets v j x ∧ Value e (add j i) x
  have dr : Definable R := by
    have dv := value_def e
    unfold Definable R cap Gets Drops DropClosed mark bit pair S
    definable
  have init : R (num 0) :=
    fun _ => ⟨num 0,two_pow_pos _,drops_start _,fun _ h => (not_lt_zero _ h).elim⟩
  have step (k : M) (ih : R k) : R (S k) := by
    intro i
    obtain ⟨x,hx⟩ := value_total e i
    have bx : lt x B := by
      rcases hx with g|⟨_,rfl⟩
      · exact (small.2 _ _ g).2
      · exact snd_lt_pair _ _
    obtain ⟨v,bv,hv,f⟩ := ih (S i)
    refine ⟨pair x v,extend_cap bx bv,drops_next x hv,?_⟩
    intro j hj
    rcases zero_or_succ j with rfl|⟨a,rfl⟩
    · rw [zero_add]
      exact ⟨x,gets_first _ _,hx⟩
    · have ha : lt a k := by
        rcases lt_succ.mp hj with u|u
        · exact lt_trans (lt_succ_self _) u
        · rw [← u]
          exact lt_succ_self _
      obtain ⟨y,hy,hp⟩ := f _ ha
      rw [succ_add,← add_succ]
      exact ⟨y,gets_next x hy,hp⟩
  have fin := (induction_on (S (add N e)) dr init step) (num 0)
  simpa only [Pad,padCap,B,add_zero] using fin

end LTF.LA34
