import LTF.A.Basic

/-!
# Dropping and reading entries in the arithmetic object language

The marked pairs (j,z) record that exactly j nonempty heads have been
removed, with z the resulting suffix. All intermediate pairs have both
coordinates at most the original list code. The bounds include the last
empty suffix but do not allow dropping an extra element from it.
-/
namespace LTF.A
variable {n : Nat}

namespace Drop

open Code

def Closed (a s : Nat) : Prop :=
  HasBit s (cons 0 a) ∧
    ∀ j, j < a → ∀ x, x < a → ∀ y, y < a → cons x y < a+1 →
      HasBit s (cons j (cons x y)) → HasBit s (cons (j+1) y)

theorem Closed.contains {a s : Nat} (h : Closed a s) (i : Nat) (hi : i ≤ length a) :
    HasBit s (cons i (drop a i)) := by
  induction i with
  | zero => rw [drop_zero]; exact h.1
  | succ i ih =>
    have hne : drop a i ≠ 0 := fun he => Nat.not_le_of_gt hi ((drop_eq_zero ..).mp he)
    have hdrop := drop_le a i
    have hx := Nat.lt_of_lt_of_le (head_lt hne) hdrop
    have hy := Nat.lt_of_lt_of_le (tail_lt hne) hdrop
    rw [drop_succ]
    apply h.2 i (Nat.lt_of_lt_of_le hi (length_le a)) _ hx _ hy
    · rw [cons_head_tail hne]; exact Nat.lt_succ_of_le hdrop
    · rw [cons_head_tail hne]; exact ih (Nat.le_of_succ_le hi)

theorem graph (a : Nat) :
    ∃ s, s < 2 ^ cons (a+1) (a+1) ∧ Closed a s ∧
      ∀ i b, i ≤ a → b ≤ a → (HasBit s (cons i b) ↔ i ≤ length a ∧ drop a i = b) := by
  obtain ⟨s, hs, hm⟩ := bit_comprehension
    (fun z => head z ≤ length a ∧ drop a (head z) = tail z) (cons (a+1) (a+1))
  have mem (i b : Nat) (hi : i ≤ a) (hb : b ≤ a) :
      HasBit s (cons i b) ↔ i ≤ length a ∧ drop a i = b := by
    have hlt : cons i b < cons (a+1) (a+1) :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        (by omega) (Nat.two_pow_pos _)
    simpa only [head_cons, tail_cons] using hm (cons i b) hlt
  refine ⟨s,hs,⟨(mem 0 a (Nat.zero_le _) (Nat.le_refl a)).mpr
    ⟨Nat.zero_le _, drop_zero _⟩, ?_⟩, mem⟩
  intro j hj x _ y hy hxy hb
  obtain ⟨_,hj'⟩ := (mem j (cons x y) (Nat.le_of_lt hj) (Nat.le_of_lt_succ hxy)).mp hb
  apply (mem (j+1) y hj (Nat.le_of_lt hy)).mpr
  constructor
  · exact Nat.lt_of_not_ge (fun le => cons_ne_zero x y
      (hj'.symm.trans ((drop_eq_zero ..).mpr le)))
  · rw [drop_succ, hj', tail_cons]

def closedG (a s : Tm n) : Bd n :=
  .conj (.bit s (.pair .zero a))
    (.all a (.all a.wk (.all a.wk.wk
      (let z : Tm (n+3) := .pair (.var 1) (.var 0)
       Bd.imp (.lt z a.wk.wk.wk.succ)
         (.imp (.bit s.wk.wk.wk (.pair (.var 2) z))
           (.bit s.wk.wk.wk (.pair (.succ (.var 2)) (.var 0))))))))

theorem eval_closedG (ρ : Env n) (a s : Tm n) :
    (closedG a s).eval ρ ↔ Closed (a.eval ρ) (s.eval ρ) := by
  simp only [closedG, Closed, Bd.eval, Bd.eval_bit, Tm.eval, Tm.eval_pair, Tm.eval_wk]
  rfl

end Drop

/-- Exact suffix graph, including the empty suffix at the last position. -/
def dropG (a i b : Tm n) : Bd n :=
  .conj (.lt i a.succ) (.conj (.lt b a.succ)
    (.all (.pow (.num 2) (.pair a.succ a.succ))
      (.imp (Drop.closedG a.wk (.var 0)) (.bit (.var 0) (.pair i.wk b.wk)))))

theorem dropG_spec (ρ : Env n) (a i b : Tm n) :
    (dropG a i b).eval ρ ↔
      i.eval ρ ≤ Code.length (a.eval ρ) ∧ Code.drop (a.eval ρ) (i.eval ρ) = b.eval ρ := by
  simp only [dropG, Bd.eval, Bd.eval_bit, Tm.eval, Tm.eval_num, Tm.eval_pair,
    Tm.eval_wk, Drop.eval_closedG]
  constructor
  · rintro ⟨hi,hb,h⟩
    obtain ⟨s,hs,cl,mem⟩ := Drop.graph (a.eval ρ)
    exact (mem _ _ (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hb)).mp (h s hs cl)
  · rintro ⟨hi,he⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_trans hi (Code.length_le _)), ?_, ?_⟩
    · rw [← he]; exact Nat.lt_succ_of_le (Code.drop_le ..)
    · intro s _ cl
      rw [← he]
      exact cl.contains _ hi

/-- Reading a slot requires an actual nonempty suffix at that position. -/
def getG (a i x : Tm n) : Bd n :=
  .ex a (dropG a.wk i.wk (.pair x.wk (.var 0)))

theorem getG_spec (ρ : Env n) (a i x : Tm n) :
    (getG a i x).eval ρ ↔
      i.eval ρ < Code.length (a.eval ρ) ∧ Code.get (a.eval ρ) (i.eval ρ) = x.eval ρ := by
  simp only [getG, Bd.eval, dropG_spec, Tm.eval_wk, Tm.eval_pair, Tm.eval]
  constructor
  · rintro ⟨y,_,_,he⟩
    constructor
    · exact Nat.lt_of_not_ge (fun le => Code.cons_ne_zero _ _
        (he.symm.trans ((Code.drop_eq_zero ..).mpr le)))
    · rw [← Code.head_drop, he, Code.head_cons]
  · rintro ⟨hi,he⟩
    have hne : Code.drop (a.eval ρ) (i.eval ρ) ≠ 0 :=
      fun h => Nat.not_le_of_gt hi ((Code.drop_eq_zero ..).mp h)
    refine ⟨_, Nat.lt_of_lt_of_le (Code.tail_lt hne) (Code.drop_le ..), Nat.le_of_lt hi, ?_⟩
    rw [← he, ← Code.head_drop]
    exact (Code.cons_head_tail hne).symm

end LTF.A
