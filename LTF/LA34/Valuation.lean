import LTF.A.DropModel

/-! Bounded assignment codes for the sparse sign diagrams. All lengths,
indices and labels in the update construction belong to the PA model. -/
namespace LTF.LA34
open LTF.A.Model

set_option maxRecDepth 4096

variable {M : Type} [Ops M]

def Value (e j x : M) : Prop :=
  Gets e j x ∨ ((¬ ∃ y, Gets e j y) ∧ x = num 1)

def Update (e i x v : M) : Prop :=
  Value v i x ∧ ∀ j, j ≠ i → ∀ y, Value e j y → Value v j y

theorem value_total (e j : M) : ∃ x, Value e j x := by
  by_cases h : ∃ x, Gets e j x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,Or.inl hx⟩
  · exact ⟨num 1,Or.inr ⟨h,rfl⟩⟩

theorem value_def (e : M) : Definable₂ (Value e) := by
  have g := gets_def e
  unfold Definable₂ Value
  definable

/-- A common code bound for lists with L entries below B. -/
def cap (L B : M) := pow (num 2) (mul (S B) L)

def Box (L B e : M) : Prop :=
  lt e (cap L B) ∧ ∀ j x, Gets e j x → lt j L ∧ lt x B

set_option maxHeartbeats 3000000 in
theorem box_def (L B : M) : Definable (Box L B) := by
  unfold Definable Box Gets Drops DropClosed mark bit pair S
  definable

variable [IsPA M]

theorem box_root {L B e : M} (hl : lt e L) (hb : lt e B) : Box L B e := by
  refine ⟨lt_trans (lt_of_lt_of_le hl (le_mul_of_pos_left (zero_lt_succ B) L))
    (lt_two_pow_self _),?_⟩
  rintro j x ⟨y,_,q⟩
  exact ⟨lt_of_le_of_lt (lt_succ.mp q.1) hl,
    lt_trans (fst_lt_pair _ y) (lt_of_le_of_lt (lt_succ.mp q.2.1) hb)⟩

private theorem cap_step {B k x v : M} (hx : lt x B) (hv : lt v (cap k B)) :
    lt (pair x v) (cap (S k) B) := by
  have eq : cap (S k) B = mul (pow (num 2) B) (mul (num 2) (cap k B)) := by
    unfold cap
    rw [mul_succ,add_comm _ (S B),pow_add,pow_succ,mul_assoc]
  rw [eq]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_two hx)
    (zero_lt_succ (mul (num 2) v)))
    (mul_le_mul_left (succ_le_of_lt (mul_lt_mul_of_pos_left hv zero_lt_two)) _)

theorem value_unique {e j x y : M} (hx : Value e j x) (hy : Value e j y) : x = y := by
  rcases hx with hx|⟨nx,hx⟩ <;> rcases hy with hy|⟨ny,hy⟩
  · exact gets_unique hx hy
  · exact (ny ⟨_,hx⟩).elim
  · exact (nx ⟨_,hy⟩).elim
  · exact hx.trans hy.symm

private theorem no_later {v n j x : M} (d : Drops v n (num 0)) (g : Gets v j x) :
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

set_option maxHeartbeats 5000000 in
private theorem realize (P : M → M → Prop) (dp : Definable₂ P)
    (B : M) (total : ∀ j, ∃ x, lt x B ∧ P j x) (n : M) :
    ∃ v, lt v (cap n B) ∧ Drops v n (num 0) ∧ ∀ j, lt j n → ∃ x, Gets v j x ∧ P j x := by
  let R := fun k : M => ∀ i, ∃ v, lt v (cap k B) ∧ Drops v k (num 0) ∧
    ∀ j, lt j k → ∃ x, Gets v j x ∧ P (add j i) x
  have dr : Definable R := by
    unfold Definable R cap Gets Drops DropClosed mark bit pair S
    definable
  have init : R (num 0) :=
    fun _ => ⟨num 0,two_pow_pos _,drops_start _,fun _ h => (not_lt_zero _ h).elim⟩
  have step (k : M) (ih : R k) : R (S k) := by
    intro i
    obtain ⟨x,bx,hx⟩ := total i
    obtain ⟨v,bv,hv,f⟩ := ih (S i)
    refine ⟨pair x v,cap_step bx bv,drops_next x hv,?_⟩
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
  have fin := (induction_on n dr init step) (num 0)
  simpa only [add_zero] using fin

/-- Repack the entire bounded list after changing coordinate i, using
the specified default on missing entries. The new code stays in the
same box, so another binder may use this construction again. -/
theorem box_update {L B e i x : M} (h : Box L B e) (one : lt (num 1) B)
    (hi : lt i L) (hx : lt x B) : ∃ v, Update e i x v ∧ Box L B v := by
  let P := fun j y => (j = i ∧ y = x) ∨ (¬ j = i ∧ Value e j y)
  have dp : Definable₂ P := by
    have d := value_def e
    unfold Definable₂ P
    definable
  have small (j y : M) (p : P j y) : lt y B := by
    rcases p with ⟨_,rfl⟩|⟨_,g|⟨_,rfl⟩⟩
    · exact hx
    · exact (h.2 _ _ g).2
    · exact one
  have total : ∀ j, ∃ y, lt y B ∧ P j y := by
    intro j
    by_cases hj : j = i
    · exact ⟨x,hx,Or.inl ⟨hj,rfl⟩⟩
    obtain ⟨y,hy⟩ := value_total e j
    have p : P j y := Or.inr ⟨hj,hy⟩
    exact ⟨y,small j y p,p⟩
  obtain ⟨v,bv,hv,f⟩ := realize P dp B total L
  refine ⟨v,⟨?_,?_⟩,bv,?_⟩
  · obtain ⟨y,g,hy⟩ := f i hi
    rcases hy with ⟨_,rfl⟩|⟨bad,_⟩
    · exact Or.inl g
    · exact (bad rfl).elim
  · intro j ne y hy
    by_cases ltj : lt j L
    · obtain ⟨z,hz,g⟩ := f _ ltj
      rcases g with ⟨bad,_⟩|⟨_,g⟩
      · exact (ne bad).elim
      · rw [value_unique hy g]
        exact Or.inl hz
    · rcases hy with g|⟨_,eq⟩
      · exact (ltj (h.2 _ _ g).1).elim
      · exact Or.inr ⟨fun ⟨_,g⟩ => ltj (no_later hv g),eq⟩
  · intro j y g
    have hj := no_later hv g
    obtain ⟨z,hz,p⟩ := f _ hj
    rw [gets_unique g hz]
    exact ⟨hj,small j z p⟩

end LTF.LA34
