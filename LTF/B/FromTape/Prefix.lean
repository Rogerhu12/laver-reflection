import LTF.H.Rows

/-!
Replay is induction on a *model* index, with a single tape for the entire
prefix. Only theorem rows allocate proof lines. Auxiliary rows can be
interleaved freely, and one source row can add several target lines.
-/
namespace LTF.B.FromTape
open LTF.A.Model
open LTF.H (Seen Digit pack digit_def digit_unique)
variable {M : Type} [Ops M]

def SeenProof (B c i q : M) : Prop := Seen B c i 5 [q]

def Stores (has : M → M → Prop) (B c i p : M) : Prop :=
  ∀ q, SeenProof B c i q → has p q

theorem seen_def (B c : M) : Definable₂ (SeenProof B c) := by
  have hd := digit_def B c
  change Definable₂ (fun i q => ∃ j, lt j i ∧
    Digit B c j (pair (num 5) (pair q (num 0))))
  unfold pair S
  definable

theorem stores_def {has : M → M → Prop} (dh : Definable₂ has)
    (B c : M) : Definable₂ (Stores has B c) := by
  have ds := seen_def B c
  unfold Stores
  definable

variable [IsPA M] {B c i l q : M}

theorem seen_succ : SeenProof B c (S i) q ↔
    SeenProof B c i q ∨ Digit B c i (pack 5 [q]) := by
  constructor
  · rintro ⟨j,hj,d⟩
    rcases lt_succ.mp hj with h | rfl
    · exact .inl ⟨j,h,d⟩
    · exact .inr d
  · rintro (⟨j,hj,d⟩|d)
    · exact ⟨j,lt_succ.mpr (.inl hj),d⟩
    · exact ⟨i,lt_succ_self _,d⟩

theorem unique_proof {a b : M}
    (h : Digit B c i (pack 5 [a])) (k : Digit B c i (pack 5 [b])) :
    a = b :=
  (pair_inj (pair_inj (digit_unique h k)).2).1

/-- Append a proof of q while preserving all previously available
conclusions. The definition puts no bound on the number of added lines. -/
def Extension (valid : M → Prop) (has : M → M → Prop) (p q t : M) : Prop :=
  valid t ∧ has t q ∧ ∀ s, has p s → has t s

theorem prefix_replay {valid : M → Prop} {has : M → M → Prop}
    (dv : Definable valid) (dh : Definable₂ has)
    (start : valid (num 0))
    (put : ∀ j, lt j l → ∀ a, Digit B c j (pack 5 [a]) →
      ∀ p, valid p → Stores has B c j p → ∃ t, Extension valid has p a t)
    (hi : le i l) : ∃ p, valid p ∧ Stores has B c i p := by
  let P := fun j => le j l → ∃ p, valid p ∧ Stores has B c j p
  have dp : Definable P := by
    have ds := stores_def dh B c
    unfold P le
    definable
  suffices h : P i from h hi
  apply induction_on i dp
  · intro _
    refine ⟨num 0,start,?_⟩
    rintro a ⟨j,hj,_⟩
    exact (not_lt_zero _ hj).elim
  intro j ih lim
  have hj := lt_of_lt_of_le (lt_succ_self j) lim
  obtain ⟨p,hp,keep⟩ := ih (.inl hj)
  by_cases d : ∃ a, Digit B c j (pack 5 [a])
  · obtain ⟨a,da⟩ := d
    obtain ⟨t,ht,ha,old⟩ := put j hj a da p hp keep
    refine ⟨t,ht,fun s hs => ?_⟩
    rcases seen_succ.mp hs with back | now
    · exact old s (keep s back)
    · exact (unique_proof da now) ▸ ha
  · refine ⟨p,hp,fun s hs => ?_⟩
    exact keep s ((seen_succ.mp hs).resolve_right (fun ds => d ⟨s,ds⟩))

/-- Replay only up to the requested occurrence, so no rule for deleting
later lines or for reiterating an earlier formula is necessary. -/
theorem replay_to {valid : M → Prop} {has finish : M → M → Prop}
    (dv : Definable valid) (dh : Definable₂ has) (start : valid (num 0))
    (put : ∀ j, lt j l → ∀ a, Digit B c j (pack 5 [a]) →
      ∀ p, valid p → Stores has B c j p →
        ∃ t, Extension valid has p a t ∧ finish t a)
    (endRow : SeenProof B c l q) : ∃ t, finish t q := by
  obtain ⟨j,hj,dj⟩ := endRow
  obtain ⟨p,hp,keep⟩ := prefix_replay dv dh start
    (B := B) (c := c) (l := l) (i := j)
    (fun i hi a da p hp keep => by
      obtain ⟨t,ht,_⟩ := put i hi a da p hp keep
      exact ⟨t,ht⟩) (.inl hj)
  obtain ⟨t,_,check⟩ := put j hj q dj p hp keep
  exact ⟨t,check⟩

end LTF.B.FromTape
