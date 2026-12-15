import LTF.B.FromTape.OperationIndex

/-! Index comparison for graph constructors whose free names may lie
above the allocator. Freshness is an explicit avoidance condition on
the actual newly bound names; no invalid Fin coercion is introduced. -/
namespace LTF.B.FromTape.OperationFreshIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index

def Away (m k x : Nat) : Prop := ∀ i, i < k → x ≠ m+i

theorem below {m k x : Nat} (h : x < m) : Away m k x := by
  intro i hi
  omega

theorem above {m k x : Nat} (h : m+k ≤ x) : Away m k x := by
  intro i hi
  omega

private theorem tail {m k x : Nat} (h : Away m (k+1) x) :
    Away (m+1) k x := by
  intro i hi e
  have no := h (i+1) (by omega)
  apply no
  omega

theorem bindSame {m n x y : Nat} (σ τ : Nat → Nat)
    (hx : x ≠ m) (hy : y ≠ n) (h : σ x = τ y) :
    atBinder m σ x = atBinder n τ y := by
  simp only [atBinder,if_neg hx,if_neg hy]
  exact congrArg (fun v : Nat => v+1) h

theorem bindSelf (m n : Nat) (σ τ : Nat → Nat) :
    atBinder m σ m = atBinder n τ n := by
  simp [atBinder]

theorem andAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') := by
  change conj (indices σ p) (indices σ q) =
    conj (indices τ p') (indices τ q')
  rw [hp,hq]

theorem arrowAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (imp p q) = indices τ (imp p' q') := by
  change imp (indices σ p) (indices σ q) =
    imp (indices τ p') (indices τ q')
  rw [hp,hq]

theorem negAt (σ τ : Nat → Nat) {p q : Formula}
    (h : indices σ p = indices τ q) :
    indices σ (neg p) = indices τ (neg q) :=
  congrArg Formula.neg h

theorem allAt (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (all m p) = indices τ (all n q) :=
  congrArg (all 0) h

theorem exAt (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (ex m p) = indices τ (ex n q) :=
  congrArg (fun a : Formula => neg (all 0 (neg a))) h

theorem doubleton (m n w x y w' x' y' : Nat) (σ τ : Nat → Nat)
    (fw : w ≠ m) (fx : x ≠ m) (fy : y ≠ m)
    (fw' : w' ≠ n) (fx' : x' ≠ n) (fy' : y' ≠ n)
    (hw : σ w = τ w') (hx : σ x = τ x') (hy : σ y = τ y') :
    indices σ (LTF.UD1.GraphForm.db m w x y) =
      indices τ (LTF.UD1.GraphForm.db n w' x' y') := by
  have aw := bindSame σ τ fw fw' hw
  have ax := bindSame σ τ fx fx' hx
  have ay := bindSame σ τ fy fy' hy
  have own := bindSelf m n σ τ
  simp only [LTF.UD1.GraphForm.db,iff,conj,indices,own,aw,ax,ay]

theorem orderedPair (m n w x y w' x' y' : Nat) (σ τ : Nat → Nat)
    (fw : Away m 3 w) (fx : Away m 3 x) (fy : Away m 3 y)
    (fw' : Away n 3 w') (fx' : Away n 3 x') (fy' : Away n 3 y')
    (hw : σ w = τ w') (hx : σ x = τ x') (hy : σ y = τ y') :
    indices σ (LTF.UD1.GraphForm.op m w x y) =
      indices τ (LTF.UD1.GraphForm.op n w' x' y') := by
  let σ₁ := atBinder m σ
  let τ₁ := atBinder n τ
  let σ₂ := atBinder (m+1) σ₁
  let τ₂ := atBinder (n+1) τ₁
  have aw : σ₂ w = τ₂ w' :=
    bindSame σ₁ τ₁ (fw 1 (by decide)) (fw' 1 (by decide))
      (bindSame σ τ (fw 0 (by decide)) (fw' 0 (by decide)) hw)
  have ax : σ₂ x = τ₂ x' :=
    bindSame σ₁ τ₁ (fx 1 (by decide)) (fx' 1 (by decide))
      (bindSame σ τ (fx 0 (by decide)) (fx' 0 (by decide)) hx)
  have ay : σ₂ y = τ₂ y' :=
    bindSame σ₁ τ₁ (fy 1 (by decide)) (fy' 1 (by decide))
      (bindSame σ τ (fy 0 (by decide)) (fy' 0 (by decide)) hy)
  have aa : σ₂ m = τ₂ n :=
    bindSame (m := m+1) (n := n+1) (x := m) (y := n) σ₁ τ₁
      (by omega) (by omega) (bindSelf m n σ τ)
  have ab : σ₂ (m+1) = τ₂ (n+1) := bindSelf (m+1) (n+1) σ₁ τ₁
  unfold LTF.UD1.GraphForm.op
  apply exAt σ τ
  apply exAt σ₁ τ₁
  apply andAt σ₂ τ₂
  · exact doubleton (m+2) (n+2) m x x n x' x' σ₂ τ₂
      (by omega) (fx 2 (by decide)) (fx 2 (by decide))
      (by omega) (fx' 2 (by decide)) (fx' 2 (by decide)) aa ax ax
  · apply andAt σ₂ τ₂
    · exact doubleton (m+2) (n+2) (m+1) x y (n+1) x' y' σ₂ τ₂
        (by omega) (fx 2 (by decide)) (fy 2 (by decide))
        (by omega) (fx' 2 (by decide)) (fy' 2 (by decide)) ab ax ay
    · exact doubleton (m+2) (n+2) w m (m+1) w' n (n+1) σ₂ τ₂
        (fw 2 (by decide)) (by omega) (by omega)
        (fw' 2 (by decide)) (by omega) (by omega) aw aa ab

theorem entry (m n f i a f' i' a' : Nat) (σ τ : Nat → Nat)
    (ff : Away m 4 f) (fi : Away m 4 i) (fa : Away m 4 a)
    (ff' : Away n 4 f') (fi' : Away n 4 i') (fa' : Away n 4 a')
    (hf : σ f = τ f') (hi : σ i = τ i') (ha : σ a = τ a') :
    indices σ (LTF.UD1.GraphForm.entry m f i a) =
      indices τ (LTF.UD1.GraphForm.entry n f' i' a') := by
  let σ₁ := atBinder m σ
  let τ₁ := atBinder n τ
  have af : σ₁ f = τ₁ f' :=
    bindSame σ τ (ff 0 (by decide)) (ff' 0 (by decide)) hf
  have ai : σ₁ i = τ₁ i' :=
    bindSame σ τ (fi 0 (by decide)) (fi' 0 (by decide)) hi
  have aa : σ₁ a = τ₁ a' :=
    bindSame σ τ (fa 0 (by decide)) (fa' 0 (by decide)) ha
  have own : σ₁ m = τ₁ n := bindSelf m n σ τ
  unfold LTF.UD1.GraphForm.entry
  apply exAt σ τ
  apply andAt σ₁ τ₁
  · change mem (σ₁ m) (σ₁ f) = mem (τ₁ n) (τ₁ f')
    rw [own,af]
  · exact orderedPair (m+1) (n+1) m i a n i' a' σ₁ τ₁
      (by intro j hj; omega) (tail fi) (tail fa)
      (by intro j hj; omega) (tail fi') (tail fa') own ai aa

#print axioms orderedPair
#print axioms entry
end LTF.B.FromTape.OperationFreshIndex
