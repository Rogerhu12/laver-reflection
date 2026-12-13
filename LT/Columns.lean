import LT.Orbit

/-! Definition 4.1. Only entries 0 through H count as part of a column.
The witness for an r-prefix is allowed to depend on r. -/

namespace Laver.Columns

abbrev Col := Nat → Nat

def image (s a : Nat) (T : Col) : Col := fun i => act s a (T i)

structure Good (s H : Nat) (T : Col) : Prop where
  top : T H < s
  strict : ∀ i j, i < j → j ≤ H → T i < T j

structure Witness (s r : Nat) (S T : Col) (a : Nat) : Prop where
  small : a < 2^s
  fix : Fix s a (S 0)
  agree : ∀ i, i ≤ r → act s a (S i) = T i
  guard : act s a (T r) ≤ T (r+1)

/-- The witness numbered r here has length r+1 in (26). -/
structure Edge (s H : Nat) (S T : Col) : Prop where
  src : Good s H S
  dst : Good s H T
  sep : S H < T 0
  atPos : ∀ r, r < H → ∃ a, Witness s r S T a

variable {s H : Nat} {S T V : Col}

theorem Good.mono (h : Good s H S) {i j : Nat} (hij : i ≤ j) (hj : j ≤ H) : S i ≤ S j := by
  rcases Nat.lt_or_eq_of_le hij with h' | h'
  · exact Nat.le_of_lt (h.strict i j h' hj)
  · exact h' ▸ Nat.le_refl _

theorem Good.lt (h : Good s H S) {i : Nat} (hi : i ≤ H) : S i < s :=
  Nat.lt_of_le_of_lt (h.mono hi (Nat.le_refl _)) h.top

theorem Good.cut (h : Good s H S) {K : Nat} (hk : K ≤ H) : Good s K S :=
  ⟨h.lt hk, fun i j hi hj => h.strict i j hi (Nat.le_trans hj hk)⟩

theorem Good.map (h : Good s H S) {a : Nat} (ha : act s a (S H) < s) :
    Good s H (image s a S) := by
  refine ⟨ha, ?_⟩
  intro i j hi hj
  have hiH := Nat.le_trans (Nat.le_of_lt hi) hj
  exact act_strict (Nat.lt_of_le_of_lt (act_mono (h.mono hiH (Nat.le_refl _))) ha)
    (h.strict i j hi hj)

theorem Edge.before (h : Edge s H S T) {i j : Nat} (hi : i ≤ H) (hj : j ≤ H) :
    S i < T j :=
  Nat.lt_of_le_of_lt (h.src.mono hi (Nat.le_refl _))
    (Nat.lt_of_lt_of_le h.sep (h.dst.mono (Nat.zero_le _) hj))

theorem Edge.cut (h : Edge s H S T) {K : Nat} (hk : K ≤ H) : Edge s K S T :=
  ⟨h.src.cut hk, h.dst.cut hk, h.before hk (Nat.zero_le _),
    fun r hr => h.atPos r (Nat.lt_of_lt_of_le hr hk)⟩

theorem Edge.map (h : Edge s H S T) {a : Nat} (ha : act s a (T H) < s) :
    Edge s H (image s a S) (image s a T) := by
  have hs := Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt
    (h.before (Nat.le_refl H) (Nat.le_refl H)))) ha
  refine ⟨h.src.map hs, h.dst.map ha, act_strict hs h.sep, ?_⟩
  intro r hr
  obtain ⟨q,hq⟩ := h.atPos r hr
  refine ⟨table s a q, table_lt _ _ _,
    fix_lift (Nat.le_of_lt (h.src.lt (Nat.zero_le _))) hq.fix a, ?_, ?_⟩
  · intro i hi
    unfold image; rw [act_intertwine, hq.agree i hi]
  · unfold image; rw [act_intertwine]
    exact act_mono hq.guard

theorem Edge.trans (h : Edge s H S T) (k : Edge s H T V) : Edge s H S V := by
  refine ⟨h.src, k.dst, Nat.lt_trans h.sep (k.before (Nat.zero_le _) (Nat.zero_le _)), ?_⟩
  intro r hr
  obtain ⟨q,hq⟩ := h.atPos r hr
  obtain ⟨d,hd⟩ := k.atPos r hr
  have fixS (i : Nat) (hi : i ≤ H) : act s d (S i) = S i :=
    hd.fix _ (h.before hi (Nat.zero_le _))
  have hf := fix_lift (Nat.le_of_lt (h.src.lt (Nat.zero_le _))) hq.fix d
  rw [fixS _ (Nat.zero_le _)] at hf
  refine ⟨table s d q, table_lt _ _ _, hf, ?_, ?_⟩
  · intro i hi
    have hh := act_intertwine s d q (S i)
    rw [fixS i (by omega), hq.agree i hi, hd.agree i hi] at hh
    exact hh
  · have gap : T (r+1) < V r := k.before hr (Nat.le_of_lt hr)
    have small : act s d (T (r+1)) < s :=
      Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt gap))
        (Nat.lt_of_le_of_lt hd.guard (k.dst.lt hr))
    have h₁ : act s d (act s q (T r)) ≤ act s d (T (r+1)) := act_mono hq.guard
    have e := act_intertwine s d q (T r)
    rw [hd.agree r (Nat.le_refl _)] at e
    rw [e]
    exact Nat.le_trans h₁ (Nat.le_trans (Nat.le_of_lt (act_strict small gap)) hd.guard)

theorem Edge.along {C : Nat → Col} {n : Nat}
    (h : ∀ i, i < n → Edge s H (C i) (C (i+1))) {i j : Nat} (hi : i < j) (hj : j ≤ n) :
    Edge s H (C i) (C j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i; exact h j hj
    exact (ih (by omega) (by omega)).trans (h j hj)

theorem image_comp (s a b : Nat) (T : Col) :
    image s (comp s a b) T = image s a (image s b T) :=
  funext (fun i => act_comp s a b (T i))

theorem image_intertwine (s a b : Nat) (T : Col) :
    image s (table s a b) (image s a T) = image s a (image s b T) :=
  funext (fun i => act_intertwine s a b (T i))

/-- The bound used for compression in (30); the source only has to lie
strictly before the target start. No bound on q acting on the target top. -/
theorem compression {r q j u : Nat} (w : Witness s r S T q)
    (ht : Good s H T) (hr : r < H) (hu : u < T 0) (hj : act s j (T (r+1)) < s) :
    act s (comp s j q) u < s := by
  rw [act_comp]
  have ht₀ := ht.mono (Nat.zero_le r) (Nat.le_of_lt hr)
  have hqu : act s q u ≤ T (r+1) := Nat.le_trans
    (act_mono (Nat.le_trans (Nat.le_of_lt hu) ht₀)) w.guard
  exact Nat.lt_of_le_of_lt (act_mono hqu) hj

end Laver.Columns
