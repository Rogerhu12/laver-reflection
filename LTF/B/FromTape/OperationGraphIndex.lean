import LTF.B.FromTape.OperationIndex
import LTF.B.FromTape.IndexRename
import LTF.B.FromTape.NumeralIndex

/-! Scoped graph indices do not depend on the numerical choice of
fresh names. Each clause is compared at its actual binder depth.
The final three operation theorems have only the free-argument
index equalities as hypotheses. -/
namespace LTF.B.FromTape.OperationIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index

/-- Bind the next k fresh names, in the order used by ArithGraph. -/
def under (m : Nat) (σ : Nat → Nat) : Nat → (Nat → Nat)
  | 0 => σ
  | k+1 => atBinder (m+k) (under m σ k)

theorem liftOld {m n : Nat} (x : Fin m) (y : Fin n)
    (σ τ : Nat → Nat) (k : Nat) (same : σ x.val = τ y.val) :
    under m σ k x.val = under n τ k y.val := by
  induction k with
  | zero => exact same
  | succ k ih =>
    have hx : x.val ≠ m+k := by have h := x.isLt; omega
    have hy : y.val ≠ n+k := by have h := y.isLt; omega
    simp only [under,atBinder,if_neg hx,if_neg hy]
    exact congrArg (fun a : Nat => a+1) ih

theorem liftFresh (m n : Nat) (σ τ : Nat → Nat) (k : Nat) :
    ∀ i, i < k → under m σ k (m+i) = under n τ k (n+i) := by
  induction k with
  | zero =>
    intro i h
    omega
  | succ k ih =>
    intro i h
    by_cases last : i = k
    · subst i
      change atBinder (m+k) (under m σ k) (m+k) =
        atBinder (n+k) (under n τ k) (n+k)
      simp [atBinder]
    · have hi : i < k := by omega
      have hm : m+i ≠ m+k := by omega
      have hn : n+i ≠ n+k := by omega
      simp only [under,atBinder,if_neg hm,if_neg hn]
      exact congrArg (fun a : Nat => a+1) (ih i hi)

private theorem andAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') := by
  change conj (indices σ p) (indices σ q) =
    conj (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem arrowAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (imp p q) = indices τ (imp p' q') := by
  change imp (indices σ p) (indices σ q) =
    imp (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem allAt (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (all m p) = indices τ (all n q) :=
  congrArg (all 0) h

private theorem exAt (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (ex m p) = indices τ (ex n q) := by
  change neg (all 0 (neg (indices (atBinder m σ) p))) =
    neg (all 0 (neg (indices (atBinder n τ) q)))
  exact congrArg (fun a : Formula => neg (all 0 (neg a))) h

private theorem eqAt (σ τ : Nat → Nat) {x y u v : Nat}
    (hx : σ x = τ u) (hy : σ y = τ v) :
    indices σ (eq x y) = indices τ (eq u v) := by
  simp only [indices,hx,hy]

private theorem memAt (σ τ : Nat → Nat) {x y u v : Nat}
    (hx : σ x = τ u) (hy : σ y = τ v) :
    indices σ (mem x y) = indices τ (mem u v) := by
  simp only [indices,hx,hy]

private theorem leAt (σ τ : Nat → Nat) {x y u v : Nat}
    (hx : σ x = τ u) (hy : σ y = τ v) :
    indices σ (LTF.U1.Arithmetic.le x y) =
      indices τ (LTF.U1.Arithmetic.le u v) := by
  simp only [LTF.U1.Arithmetic.le,indices,hx,hy]

theorem pairsForm {m n : Nat}
    (f y : Fin m) (f' y' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val) :
    indices σ (OperationSyntax.pairs m f.val y.val) =
      indices τ (OperationSyntax.pairs n f'.val y'.val) := by
  unfold OperationSyntax.pairs
  apply allAt σ τ
  apply arrowAt (under m σ 1) (under n τ 1)
  · exact memAt _ _ (liftFresh m n σ τ 1 0 (by decide))
      (liftOld f f' σ τ 1 hf)
  · apply exAt (under m σ 1) (under n τ 1)
    apply exAt (under m σ 2) (under n τ 2)
    apply andAt (under m σ 3) (under n τ 3)
    · exact leAt _ _ (liftFresh m n σ τ 3 1 (by decide))
        (liftOld y y' σ τ 3 hy)
    · apply andAt (under m σ 3) (under n τ 3)
      · exact naturalIndices (m+2) (n+2) _ _
          (liftFresh m n σ τ 3 2 (by decide))
      · exact orderedPairForm
          (⟨m,by omega⟩ : Fin (m+3)) ⟨m+1,by omega⟩ ⟨m+2,by omega⟩
          (⟨n,by omega⟩ : Fin (n+3)) ⟨n+1,by omega⟩ ⟨n+2,by omega⟩
          (under m σ 3) (under n τ 3)
          (liftFresh m n σ τ 3 0 (by decide))
          (liftFresh m n σ τ 3 1 (by decide))
          (liftFresh m n σ τ 3 2 (by decide))

theorem totalForm {m n : Nat}
    (f y : Fin m) (f' y' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val) :
    indices σ (OperationSyntax.totalAt m f.val y.val) =
      indices τ (OperationSyntax.totalAt n f'.val y'.val) := by
  change indices σ (LTF.UD1.GraphForm.totalAt m f.val y.val) =
    indices τ (LTF.UD1.GraphForm.totalAt n f'.val y'.val)
  unfold LTF.UD1.GraphForm.totalAt
  apply allAt σ τ
  apply arrowAt (under m σ 1) (under n τ 1)
  · exact leAt _ _ (liftFresh m n σ τ 1 0 (by decide))
      (liftOld y y' σ τ 1 hy)
  · apply exAt (under m σ 1) (under n τ 1)
    apply andAt (under m σ 2) (under n τ 2)
    · exact entryForm f.castSucc.castSucc
        (Fin.last m).castSucc (Fin.last (m+1))
        f'.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
        (under m σ 2) (under n τ 2)
        (liftOld f f' σ τ 2 hf)
        (liftFresh m n σ τ 2 0 (by decide))
        (liftFresh m n σ τ 2 1 (by decide))
    · apply allAt (under m σ 2) (under n τ 2)
      apply arrowAt (under m σ 3) (under n τ 3)
      · exact entryForm f.castSucc.castSucc.castSucc
          (Fin.last m).castSucc.castSucc (Fin.last (m+2))
          f'.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n+2))
          (under m σ 3) (under n τ 3)
          (liftOld f f' σ τ 3 hf)
          (liftFresh m n σ τ 3 0 (by decide))
          (liftFresh m n σ τ 3 2 (by decide))
      · exact eqAt _ _ (liftFresh m n σ τ 3 2 (by decide))
          (liftFresh m n σ τ 3 1 (by decide))

theorem initialForm {m n : Nat}
    (f : Fin m) (f' : Fin n) (σ τ : Nat → Nat) {p q : Formula}
    (hf : σ f.val = τ f'.val)
    (hp : indices (under m σ 2) p = indices (under n τ 2) q) :
    indices σ (OperationSyntax.initial m f.val p) =
      indices τ (OperationSyntax.initial n f'.val q) := by
  unfold OperationSyntax.initial
  apply exAt σ τ
  apply exAt (under m σ 1) (under n τ 1)
  apply andAt (under m σ 2) (under n τ 2)
  · exact numeralIndices 0 m n _ _ (liftFresh m n σ τ 2 0 (by decide))
  · apply andAt (under m σ 2) (under n τ 2)
    · exact entryForm f.castSucc.castSucc
        (Fin.last m).castSucc (Fin.last (m+1))
        f'.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
        (under m σ 2) (under n τ 2)
        (liftOld f f' σ τ 2 hf)
        (liftFresh m n σ τ 2 0 (by decide))
        (liftFresh m n σ τ 2 1 (by decide))
    · exact hp

theorem stepsForm {m n : Nat}
    (f y : Fin m) (f' y' : Fin n) (σ τ : Nat → Nat) {p q : Formula}
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val)
    (hp : indices (under m σ 4) p = indices (under n τ 4) q) :
    indices σ (OperationSyntax.steps m f.val y.val p) =
      indices τ (OperationSyntax.steps n f'.val y'.val q) := by
  unfold OperationSyntax.steps
  apply allAt σ τ
  apply arrowAt (under m σ 1) (under n τ 1)
  · exact memAt _ _ (liftFresh m n σ τ 1 0 (by decide))
      (liftOld y y' σ τ 1 hy)
  · apply allAt (under m σ 1) (under n τ 1)
    apply arrowAt (under m σ 2) (under n τ 2)
    · exact successorIndices m (m+1) n (n+1) _ _
        (liftFresh m n σ τ 2 0 (by decide))
        (liftFresh m n σ τ 2 1 (by decide))
    · apply allAt (under m σ 2) (under n τ 2)
      apply arrowAt (under m σ 3) (under n τ 3)
      · exact entryForm f.castSucc.castSucc.castSucc
          (Fin.last m).castSucc.castSucc (Fin.last (m+2))
          f'.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n+2))
          (under m σ 3) (under n τ 3)
          (liftOld f f' σ τ 3 hf)
          (liftFresh m n σ τ 3 0 (by decide))
          (liftFresh m n σ τ 3 2 (by decide))
      · apply allAt (under m σ 3) (under n τ 3)
        apply arrowAt (under m σ 4) (under n τ 4)
        · exact entryForm f.castSucc.castSucc.castSucc.castSucc
            (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3))
            f'.castSucc.castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3))
            (under m σ 4) (under n τ 4)
            (liftOld f f' σ τ 4 hf)
            (liftFresh m n σ τ 4 1 (by decide))
            (liftFresh m n σ τ 4 3 (by decide))
        · exact hp

/-- The base and step are compared in precisely their three- and
five-binder environments, including the outer function witness. -/
theorem graphForm {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    {base step base' step' : Formula}
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val)
    (hb : indices (under m σ 3) base = indices (under n τ 3) base')
    (hs : indices (under m σ 5) step = indices (under n τ 5) step') :
    indices σ (OperationSyntax.graph m x.val y.val z.val base step) =
      indices τ (OperationSyntax.graph n x'.val y'.val z'.val base' step') := by
  unfold OperationSyntax.graph
  apply andAt σ τ
  · exact naturalIndices x.val x'.val σ τ hx
  · apply andAt σ τ
    · exact naturalIndices y.val y'.val σ τ hy
    · apply exAt σ τ
      apply andAt (under m σ 1) (under n τ 1)
      · exact pairsForm (Fin.last m) y.castSucc (Fin.last n) y'.castSucc
          (under m σ 1) (under n τ 1)
          (liftFresh m n σ τ 1 0 (by decide))
          (liftOld y y' σ τ 1 hy)
      · apply andAt (under m σ 1) (under n τ 1)
        · exact totalForm (Fin.last m) y.castSucc (Fin.last n) y'.castSucc
            (under m σ 1) (under n τ 1)
            (liftFresh m n σ τ 1 0 (by decide))
            (liftOld y y' σ τ 1 hy)
        · apply andAt (under m σ 1) (under n τ 1)
          · exact initialForm (Fin.last m) (Fin.last n)
              (under m σ 1) (under n τ 1)
              (liftFresh m n σ τ 1 0 (by decide)) hb
          · apply andAt (under m σ 1) (under n τ 1)
            · exact stepsForm (Fin.last m) y.castSucc (Fin.last n) y'.castSucc
                (under m σ 1) (under n τ 1)
                (liftFresh m n σ τ 1 0 (by decide))
                (liftOld y y' σ τ 1 hy) hs
            · exact entryForm (Fin.last m) y.castSucc z.castSucc
                (Fin.last n) y'.castSucc z'.castSucc
                (under m σ 1) (under n τ 1)
                (liftFresh m n σ τ 1 0 (by decide))
                (liftOld y y' σ τ 1 hy) (liftOld z z' σ τ 1 hz)

theorem additionForm {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (OperationSyntax.addition m x.val y.val z.val) =
      indices τ (OperationSyntax.addition n x'.val y'.val z'.val) := by
  unfold OperationSyntax.addition
  apply graphForm x y z x' y' z' σ τ hx hy hz
  · exact eqAt _ _ (liftOld x x' σ τ 3 hx)
      (liftFresh m n σ τ 3 2 (by decide))
  · exact successorIndices (m+3) (m+4) (n+3) (n+4) _ _
      (liftFresh m n σ τ 5 3 (by decide))
      (liftFresh m n σ τ 5 4 (by decide))

theorem multiplicationForm {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (OperationSyntax.multiplication m x.val y.val z.val) =
      indices τ (OperationSyntax.multiplication n x'.val y'.val z'.val) := by
  unfold OperationSyntax.multiplication
  apply graphForm x y z x' y' z' σ τ hx hy hz
  · exact numeralIndices 0 (m+2) (n+2) _ _
      (liftFresh m n σ τ 3 2 (by decide))
  · exact additionForm (Fin.last (m+3)).castSucc
      x.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))
      (Fin.last (n+3)).castSucc x'.castSucc.castSucc.castSucc.castSucc.castSucc
      (Fin.last (n+4)) (under m σ 5) (under n τ 5)
      (liftFresh m n σ τ 5 3 (by decide))
      (liftOld x x' σ τ 5 hx) (liftFresh m n σ τ 5 4 (by decide))

theorem exponentiationForm {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (OperationSyntax.exponentiation m x.val y.val z.val) =
      indices τ (OperationSyntax.exponentiation n x'.val y'.val z'.val) := by
  unfold OperationSyntax.exponentiation
  apply graphForm x y z x' y' z' σ τ hx hy hz
  · exact numeralIndices 1 (m+2) (n+2) _ _
      (liftFresh m n σ τ 3 2 (by decide))
  · exact multiplicationForm (Fin.last (m+3)).castSucc
      x.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))
      (Fin.last (n+3)).castSucc x'.castSucc.castSucc.castSucc.castSucc.castSucc
      (Fin.last (n+4)) (under m σ 5) (under n τ 5)
      (liftFresh m n σ τ 5 3 (by decide))
      (liftOld x x' σ τ 5 hx) (liftFresh m n σ τ 5 4 (by decide))

/- The remaining declarations retain the actual ArithGraph targets. -/

theorem pairsOnly {m n : Nat}
    (f y : Fin m) (f' y' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val) :
    indices σ (fromB (LTF.B.ArithGraph.pairsOnly f y).body) =
      indices τ (fromB (LTF.B.ArithGraph.pairsOnly f' y').body) := by
  rw [OperationSyntax.pairsEq,OperationSyntax.pairsEq]
  exact pairsForm f y f' y' σ τ hf hy

theorem totalSingle {m n : Nat}
    (f y : Fin m) (f' y' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val) :
    indices σ (fromB (LTF.B.ArithGraph.totalSingle f y).body) =
      indices τ (fromB (LTF.B.ArithGraph.totalSingle f' y').body) := by
  rw [OperationSyntax.totalEq,OperationSyntax.totalEq]
  exact totalForm f y f' y' σ τ hf hy

theorem starts {m n : Nat}
    (base base' : LTF.B.ArithGraph.Binary)
    (x f : Fin m) (x' f' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val)
    (hb : indices (under m σ 2)
        (fromB (base (LTF.B.ArithGraph.u₂ x) (Fin.last (m+1))).body) =
      indices (under n τ 2)
        (fromB (base' (LTF.B.ArithGraph.u₂ x') (Fin.last (n+1))).body)) :
    indices σ (fromB (LTF.B.ArithGraph.starts base x f).body) =
      indices τ (fromB (LTF.B.ArithGraph.starts base' x' f').body) := by
  rw [OperationSyntax.initialEq,OperationSyntax.initialEq]
  exact initialForm f f' σ τ hf hb

theorem steps {m n : Nat}
    (next next' : LTF.B.ArithGraph.Ternary)
    (x y f : Fin m) (x' y' f' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val) (hy : σ y.val = τ y'.val)
    (hs : indices (under m σ 4)
        (fromB (next (LTF.B.ArithGraph.u₄ x)
          (Fin.last (m+2)).castSucc (Fin.last (m+3))).body) =
      indices (under n τ 4)
        (fromB (next' (LTF.B.ArithGraph.u₄ x')
          (Fin.last (n+2)).castSucc (Fin.last (n+3))).body)) :
    indices σ (fromB (LTF.B.ArithGraph.steps next x y f).body) =
      indices τ (fromB (LTF.B.ArithGraph.steps next' x' y' f').body) := by
  rw [OperationSyntax.stepsEq,OperationSyntax.stepsEq]
  exact stepsForm f y f' y' σ τ hf hy hs

theorem recursion {m n : Nat}
    (base base' : LTF.B.ArithGraph.Binary)
    (next next' : LTF.B.ArithGraph.Ternary)
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val)
    (hb : indices (under m σ 3)
        (fromB (base (LTF.B.ArithGraph.u₃ x) (Fin.last (m+2))).body) =
      indices (under n τ 3)
        (fromB (base' (LTF.B.ArithGraph.u₃ x') (Fin.last (n+2))).body))
    (hs : indices (under m σ 5)
        (fromB (next (LTF.B.ArithGraph.u₄ x.castSucc)
          (Fin.last (m+3)).castSucc (Fin.last (m+4))).body) =
      indices (under n τ 5)
        (fromB (next' (LTF.B.ArithGraph.u₄ x'.castSucc)
          (Fin.last (n+3)).castSucc (Fin.last (n+4))).body)) :
    indices σ (fromB (LTF.B.ArithGraph.recursion base next x y z).body) =
      indices τ (fromB (LTF.B.ArithGraph.recursion base' next' x' y' z').body) := by
  rw [OperationSyntax.graphEq,OperationSyntax.graphEq]
  exact graphForm x y z x' y' z' σ τ hx hy hz hb hs

theorem addition {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (fromB (LTF.B.ArithGraph.addition x y z).body) =
      indices τ (fromB (LTF.B.ArithGraph.addition x' y' z').body) := by
  rw [OperationSyntax.additionEq,OperationSyntax.additionEq]
  exact additionForm x y z x' y' z' σ τ hx hy hz

theorem multiplication {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (fromB (LTF.B.ArithGraph.multiplication x y z).body) =
      indices τ (fromB (LTF.B.ArithGraph.multiplication x' y' z').body) := by
  rw [OperationSyntax.multiplicationEq,OperationSyntax.multiplicationEq]
  exact multiplicationForm x y z x' y' z' σ τ hx hy hz

theorem exponentiation {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val)
    (hz : σ z.val = τ z'.val) :
    indices σ (fromB (LTF.B.ArithGraph.exponentiation x y z).body) =
      indices τ (fromB (LTF.B.ArithGraph.exponentiation x' y' z').body) := by
  rw [OperationSyntax.exponentiationEq,OperationSyntax.exponentiationEq]
  exact exponentiationForm x y z x' y' z' σ τ hx hy hz

#print axioms pairsOnly
#print axioms totalSingle
#print axioms recursion
#print axioms addition
#print axioms multiplication
#print axioms exponentiation
end LTF.B.FromTape.OperationIndex
