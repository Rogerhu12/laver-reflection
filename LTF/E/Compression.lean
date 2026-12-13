import LTF.E.Tests

/-! A command at distance m+1 from a usable source is tested by
compressing the first m edges. All row restrictions are explicit. -/
namespace LTF.E
open Laver Laver.Columns

variable {s H r n m j : Nat} {S T B : Col} {C : Nat → Col}
  {X Y : Type} {x : X}

structure Run (s H : Nat) (B : Col) (n : Nat) (C : Nat → Col) : Prop where
  first : Edge s H B (C 0)
  edges : ∀ i, i < n → Edge s H (C i) (C (i+1))

theorem Run.atPos (u : Run s H B n C) {i : Nat} (hi : i ≤ n) : Edge s H B (C i) := by
  cases i with
  | zero => exact u.first
  | succ i => exact u.first.trans (Edge.along u.edges (Nat.zero_lt_succ _) hi)

theorem Run.take (u : Run s H B n C) (hm : m ≤ n) : Run s H B m C :=
  ⟨u.first, fun i hi => u.edges i (Nat.lt_of_lt_of_le hi hm)⟩

theorem Run.drop (u : Run s H B (n+m) C) : Run s H B m (fun i => C (n+i)) :=
  ⟨u.atPos (Nat.le_add_right _ _), fun i hi => u.edges (n+i) (by omega)⟩

theorem Run.bound (u : Run s H B n C) (hj : act s j (C n H) < s)
    {i k : Nat} (hi : i ≤ n) (hk : k ≤ H) : act s j (C i k) < s := by
  apply Nat.lt_of_le_of_lt (act_mono _) hj
  rcases Nat.lt_or_eq_of_le hi with hi | hi
  · exact Nat.le_of_lt ((Edge.along u.edges hi (Nat.le_refl _)).before hk (Nat.le_refl _))
  · subst i; exact (u.atPos (Nat.le_refl _)).dst.mono hk (Nat.le_refl _)

theorem mapBase (e : Edge s H B S) (hj : Row s (B H+1) j)
    (hs : act s j (S H) < s) : Edge s H B (image s j S) := by
  have f (i : Nat) (hi : i ≤ H) : image s j B i = B i :=
    hj.fix _ (Nat.lt_succ_of_le (e.src.mono hi (Nat.le_refl _)))
  have m := e.map hs
  refine ⟨e.src,m.dst,?_,?_⟩
  · rw [← f H (Nat.le_refl _)]; exact m.sep
  · intro k hk
    obtain ⟨q,w⟩ := m.atPos k hk
    refine ⟨q,w.small,?_,?_,w.guard⟩
    · rw [← f 0 (Nat.zero_le _)]; exact w.fix
    · intro i hi; rw [← f i (by omega : i ≤ H)]; exact w.agree i hi

theorem Run.map (u : Run s H B n C) (hj : Row s (B H+1) j)
    (ht : act s j (C n H) < s) : Run s H B n (fun i => image s j (C i)) :=
  ⟨mapBase u.first hj (u.bound ht (Nat.zero_le _) (Nat.le_refl _)),
    fun i hi => (u.edges i hi).map (u.bound ht hi (Nat.le_refl _))⟩

variable {P : Slots s (B H+1) X} {Q : Slots s (B H+1) Y}
  {D : X × Y → Col → Prop} {Γ : X → Col → Prop}

/-- No hypothesis on the top of the last column under j. -/
theorem compress (u : Run s H B (m+1) C) (hr : r < H)
    (hx : P.ok (C 0 0) x) (hj : Row s (B H+1) j)
    (ht : act s j (C (m+1) (r+1)) < s) :
    ∃ k, Row s (B H+1) k ∧ act s k (C m H) < s ∧
      (∀ i, i ≤ r → act s k (C 0 i) = act s j (C (m+1) i)) ∧
      P.push k (act s k (C 0 0)) x =
        P.push j (act s j (C (m+1) 0)) (P.push 0 (C (m+1) 0) x) := by
  have e := Edge.along u.edges (Nat.zero_lt_succ m) (Nat.le_refl _)
  obtain ⟨q,w⟩ := e.atPos r hr
  have hq : Row s (B H+1) q :=
    ⟨w.small, fun i hi => w.fix _ (Nat.lt_of_lt_of_le hi u.first.sep)⟩
  have hq₀ := w.agree 0 (Nat.zero_le _)
  have end₀ := e.dst.lt (Nat.zero_le _)
  have jt₀ := Nat.lt_of_le_of_lt (act_mono (e.dst.mono
    (Nat.zero_le (r+1)) hr)) ht
  refine ⟨comp s j q, hj.comp hq,
    compression w e.dst hr (u.edges m (Nat.lt_succ_self _)).sep ht, ?_, ?_⟩
  · intro i hi; rw [act_comp, w.agree i hi]
  · rw [act_comp, hq₀, ← P.mul hx hq (Nat.le_of_eq hq₀) end₀ hj (Nat.le_refl _) jt₀,
      P.fixed hx hq w.fix (Nat.le_of_eq hq₀) end₀]

/-- Γ may include any side conditions preserved by actions on whole columns.
The extra tuple y has no condition at the original source. -/
theorem abstraction (a : Test (P.prod Q) r D) (hr : r < H)
    (cov : ∀ {T z j}, Edge s H B T → P.ok (T 0) z → Row s (B H+1) j →
      act s j (T H) < s → Γ z T → Γ (P.push j (act s j (T 0)) z) (image s j T))
    (cl : ∀ {L z y}, Run s H B m L → P.ok (L 0 0) z → Q.ok (L 0 0) y →
      Γ z (L 0) → D (z,y) (L 0) → False)
    (u : Run s H B (m+1) C) (hx : P.ok (C 0 0) x) (g : Γ x (C 0)) :
    command P Q r D (P.push 0 (C (m+1) 0) x) (C (m+1)) := by
  intro j hj ht y hy d
  obtain ⟨k,hk,hkm,he,hxk⟩ := compress u hr hx hj ht
  have e := he 0 (Nat.zero_le _)
  have t := u.take (Nat.le_succ m)
  have hk₀ := t.bound hkm (Nat.zero_le _) (Nat.zero_le _)
  have hkH := t.bound hkm (Nat.zero_le _) (Nat.le_refl _)
  have hm := t.map hk hkm
  have hxy : Q.ok (act s k (C 0 0)) y := by rwa [e]
  apply cl hm (P.valid hx hk (Nat.le_refl _) hk₀) hxy (cov u.first hx hk hkH g)
  have endF := (frontOf (u.atPos (Nat.le_refl _))).cut hr
  have endJ := (endF.map ht).cut (Nat.le_succ r)
  have hxj : P.ok (act s j (C (m+1) 0)) (P.push k (act s k (C 0 0)) x) := by
    rw [← e]
    exact P.valid hx hk (Nat.le_refl _) hk₀
  apply a.congr (x := (P.push k (act s k (C 0 0)) x,y)) endJ ((frontOf hm.first).cut (Nat.le_of_lt hr)) ⟨hxj,hy⟩
    (fun i hi => (he i hi).symm)
  rwa [hxk]

end LTF.E
