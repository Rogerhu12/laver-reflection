import LTF.A.Comprehension
import LTF.A.Relations

/-! # Exact suffixes and reads in arbitrary PA models

The intersection of the finite closed graphs need not be enumerated
externally. Comprehension at the correct internal square bound allows
one to recover the final transition of every accepted judgment.
-/
namespace LTF.A.Model
variable {M : Type} [Ops M]

theorem drops_def (a : M) : Definable₂ (Drops a) := by
  unfold Definable₂ Drops DropClosed mark bit pair S
  definable

theorem gets_def (a : M) : Definable₂ (Gets a) := by
  have d := drops_def a
  unfold Definable₂ Gets pair S
  definable

variable [IsPA M] {a i b x y v : M}

theorem drops_start (a : M) : Drops a (num 0) a :=
  ⟨zero_lt_succ a,lt_succ_self a,fun _ _ h => h.1⟩

theorem drops_step (hi : lt i a) (hx : lt x a) (hb : lt b a)
    (hxb : le (pair x b) a) (h : Drops a i (pair x b)) : Drops a (S i) b :=
  ⟨succ_lt_succ hi, lt_trans hb (lt_succ_self a),
    fun s hs cl => cl.2 i hi x hx b hb (lt_succ.mpr hxb) (h.2.2 s hs cl)⟩

namespace Suffix

def Last (a i b : M) : Prop :=
  (i = num 0 ∧ b = a) ∨ ∃ j x, i = S j ∧ lt j a ∧ lt x a ∧ lt b a ∧
    le (pair x b) a ∧ Drops a j (pair x b)

omit [IsPA M] in
theorem last_def (a : M) : Definable₂ (Last a) := by
  have d := drops_def a
  unfold Definable₂ Last le pair S
  definable

theorem Last.drops (h : Last a i b) : Drops a i b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨j,z,rfl,hj,hz,hb,hzb,hd⟩
  · exact drops_start _
  · exact drops_step hj hz hb hzb hd

/-- Seed or one transition from the intersection. This predicate
defines a closed graph, so it contains the intersection itself. -/
theorem inversion (h : Drops a i b) : Last a i b := by
  obtain ⟨s,hs,mem⟩ := square (last_def a) (S a)
  have cl : DropClosed a s := by
    refine ⟨(mem _ _ (zero_lt_succ _) (lt_succ_self _)).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    intro j hj z hz t ht hzt mx
    have cur := (mem _ _ (lt_trans hj (lt_succ_self a)) hzt).mp mx
    apply (mem _ _ (succ_lt_succ hj) (lt_trans ht (lt_succ_self a))).mpr
    exact .inr ⟨j,z,rfl,hj,hz,ht,lt_succ.mp hzt,cur.drops⟩
  exact (mem i b h.1 h.2.1).mp (h.2.2 s hs cl)

end Suffix

theorem drops_zero : Drops a (num 0) b ↔ b = a := by
  constructor
  · intro h
    rcases Suffix.inversion h with ⟨_,e⟩ | ⟨j,_,e,_⟩
    · exact e
    · exact False.elim (succ_ne_zero j e.symm)
  · rintro rfl
    exact drops_start _

theorem drops_pair : Drops a (S i) b ↔ ∃ x, lt i a ∧ lt x a ∧ lt b a ∧
    le (pair x b) a ∧ Drops a i (pair x b) := by
  constructor
  · intro h
    rcases Suffix.inversion h with ⟨e,_⟩ | ⟨j,z,e,hz⟩
    · exact False.elim (succ_ne_zero i e)
    · have eq := succ_inj e
      subst j
      exact ⟨z,hz⟩
  · rintro ⟨z,hi,hz,hb,hzb,hd⟩
    exact drops_step hi hz hb hzb hd

theorem drops_unique (h : Drops a i x) (k : Drops a i y) : x = y := by
  have d := drops_def a
  suffices f : ∀ z t, Drops a i z → Drops a i t → z = t from f x y h k
  apply induction_on i (show Definable (fun j => ∀ z t, Drops a j z → Drops a j t → z = t) from by definable)
  · exact fun _ _ hz ht => (drops_zero.mp hz).trans (drops_zero.mp ht).symm
  · intro j ih z t hz ht
    obtain ⟨u,_,_,_,_,hu⟩ := drops_pair.mp hz
    obtain ⟨v,_,_,_,_,hv⟩ := drops_pair.mp ht
    exact (pair_inj (ih _ _ hu hv)).2

theorem gets_unique (h : Gets a i x) (k : Gets a i y) : x = y := by
  obtain ⟨_,_,hx⟩ := h
  obtain ⟨_,_,hy⟩ := k
  exact (pair_inj (drops_unique hx hy)).1

theorem gets_first (x a : M) : Gets (pair x a) (num 0) x :=
  ⟨a,snd_lt_pair x a,drops_start _⟩

theorem drops_next (x : M) (h : Drops a i b) : Drops (pair x a) (S i) b := by
  have d := drops_def a
  have d' := drops_def (pair x a)
  have ha := snd_lt_pair x a
  suffices f : ∀ t, Drops a i t → Drops (pair x a) (S i) t from f b h
  apply induction_on i (show Definable (fun j => ∀ t, Drops a j t → Drops (pair x a) (S j) t) from by unfold S; definable)
  · intro t ht
    rw [drops_zero.mp ht]
    exact drops_step (lt_of_le_of_lt (zero_le _) ha) (fst_lt_pair x a) ha
      (le_refl _) (drops_start _)
  · intro j ih t ht
    obtain ⟨u,hj,hu,ht,hut,hd⟩ := drops_pair.mp ht
    exact drops_step (lt_of_le_of_lt (succ_le_of_lt hj) ha) (lt_trans hu ha)
      (lt_trans ht ha) (le_trans hut (le_of_lt ha)) (ih _ hd)

theorem gets_next (x : M) (h : Gets a i v) : Gets (pair x a) (S i) v := by
  obtain ⟨y,hy,hd⟩ := h
  exact ⟨y,lt_trans hy (snd_lt_pair x a),drops_next x hd⟩

end LTF.A.Model
