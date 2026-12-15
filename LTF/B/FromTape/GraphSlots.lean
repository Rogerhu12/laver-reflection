import LTF.B.FromTape.GraphNames

/-! The free slots of the fixed graph are 0, 1, 2. Its remaining
slots count the local binders. Every binder used by the concrete
source is below the temporary chosen above the original value code.
This gives the bound for the corresponding standard slot as well. -/
namespace LTF.B.FromTape.GraphTemplate
open LTF.A.Model
open Change (diff)
variable {M : Type} [Ops M] {x y z u v w a t old : M} {p : Fm}

def count (a : M) : Nat → M
  | 0 => a
  | i+1 => S (count a i)

def levels (x y z a : M) : Nat → M
  | 0 => x
  | 1 => y
  | 2 => z
  | i+3 => count a i

def atLow (p : Fm) (x y z : M) := render (levels x y z (num 3)) p

structure Represents (src : M → M → M → M → M) (p : Fm) : Prop where
  shape : layered 3 p = true
  eval : ∀ x y z a, render (levels x y z a) p = src x y z a

variable [IsPA M] {src : M → M → M → M → M}

private theorem count_num (i : Nat) : count (num 3 : M) i = num (i+3) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [count,ih,← numeral (i+3)] <;> rfl

theorem low_code (p : Fm) : atLow p (num 0 : M) (num 1) (num 2) = num p.code := by
  have e : levels (num 0 : M) (num 1) (num 2) (num 3) = num := by
    funext i
    match (generalizing := true) i with
    | 0 | 1 | 2 => rfl
    | n+3 => exact count_num n
  unfold atLow
  rw [e,renderNum]

private theorem stepLe (h : le x y) : le (S x) (S y) := by
  rcases h with h|h
  · exact .inl (succ_lt_succ h)
  · exact .inr (congrArg S h)

private theorem count_mono (h : le x y) (i : Nat) : le (count x i) (count y i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact stepLe ih

private theorem count_strict (a : M) {i j : Nat} (h : i < j) : lt (count a i) (count a j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i
      exact lt_succ_self _
    · exact lt_trans (ih (by omega)) (lt_succ_self _)

def Below (p : Fm) (a z : M) :=
  ∀ n, Uses p (n+3) → lt (count a n) z

private theorem lower (h : Below p (S (S (S old))) z) : Below p (num 3) z := by
  have k : le (num 3) (S (S (S old))) := by
    rw [numeral 2,numeral 1,numeral 0]
    exact stepLe (stepLe (stepLe (le_of_not_lt (not_lt_zero old))))
  exact fun n u => lt_of_le_of_lt (count_mono k n) (h n u)

private theorem separate (h : Below p a z) (zx : lt z x) (xy : lt x y) :
    Separated 3 p (levels x y z a) := by
  intro j u hj i hi
  match (generalizing := true) j with
  | 0 | 1 | 2 => omega
  | n+3 =>
    have hz := h n u
    match (generalizing := true) i with
    | 0 => exact (diff (lt_trans hz zx)).symm
    | 1 => exact (diff (lt_trans hz (lt_trans zx xy))).symm
    | 2 => exact (diff hz).symm
    | m+3 => exact diff (count_strict a (i := m) (j := n) (by omega))

private theorem move {i : Nat} (hi : i < 3) (ok : layered 3 p = true)
    (small : Below p (num 3) t)
    (hu : Source.Change (num i) t x u) (hv : Source.Change (num i) t y v)
    (hw : Source.Change (num i) t z w) :
    ChangeNames (num i) t (atLow p x y z) (atLow p u v w) := by
  unfold atLow
  refine Tracks.change ?_ ok
  intro j use
  match (generalizing := true) j with
  | 0 => exact ⟨hu,fun e => by omega⟩
  | 1 => exact ⟨hv,fun e => by omega⟩
  | 2 => exact ⟨hw,fun e => by omega⟩
  | n+3 =>
    have e : count (num 3 : M) n ≠ num i := by
      rw [count_num]
      exact (diff (num_lt.mpr (by omega : i < n+3))).symm
    exact ⟨.inr ⟨e,rfl⟩,fun _ => ⟨e,diff (small n use),rfl⟩⟩

private theorem stay {i j : Nat} (t : M) (e : i ≠ j) : Source.Change (num j) t (num i) (num i) :=
  .inr ⟨fun h => e (num_inj.mp h),rfl⟩

theorem Represents.place (g : Represents src p)
    (h : lt (src (S old) (S (S old)) old (S (S (S old)))) z)
    (lo : lt (num 7) z) (zx : lt z x) (xy : lt x y) :
    ChangeNames (num 2) z (num p.code) (atLow p (num 0) (num 1) z) ∧
    ChangeNames (num 0) x (atLow p (num 0) (num 1) z) (atLow p x (num 1) z) ∧
    ChangeNames (num 1) y (atLow p x (num 1) z) (atLow p x y z) ∧
    Pad.Both (atLow p x y z) (src x y z (S (S (S old)))) := by
  have b : Below p (S (S (S old))) z := by
    rw [← g.eval] at h
    intro n u
    exact below (i := n+3) h u
  have m := lower b
  have m₁ : Below p (num 3) x := fun n u => lt_trans (m n u) zx
  have m₂ : Below p (num 3) y := fun n u => lt_trans (m₁ n u) xy
  have ez : num 0 ≠ z := diff (lt_trans (num_lt.mpr (by decide : 0 < 7)) lo)
  have e : num 1 ≠ z := diff (lt_trans (num_lt.mpr (by decide : 1 < 7)) lo)
  have ex : num 1 ≠ x := diff (lt_trans (num_lt.mpr (by decide : 1 < 7)) (lt_trans lo zx))
  refine ⟨?_,?_,?_,?_⟩
  · rw [← low_code]
    exact move (i := 2) (by decide) g.shape m
      (stay z (by decide : 0 ≠ 2)) (stay z (by decide : 1 ≠ 2)) (.inl ⟨rfl,rfl⟩)
  · exact move (i := 0) (by decide) g.shape m₁
      (.inl ⟨rfl,rfl⟩) (stay x (by decide : 1 ≠ 0)) (.inr ⟨ez.symm,rfl⟩)
  · exact move (i := 1) (by decide) g.shape m₂
      (.inr ⟨ex.symm,rfl⟩) (.inl ⟨rfl,rfl⟩) (.inr ⟨e.symm,rfl⟩)
  · rw [← g.eval]
    apply equivalence g.shape (separate m zx xy) (separate b zx xy)
    intro i hi
    match (generalizing := true) i with
    | 0 | 1 | 2 => rfl
    | n+3 => omega

#check Represents.place
#print axioms Represents.place
end LTF.B.FromTape.GraphTemplate
