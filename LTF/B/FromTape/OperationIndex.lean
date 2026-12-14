import LTF.B.FromTape.WitnessIndex
import LTF.UD1.GraphForm

/-! Cross-scope indices for the actual finite graph entry constructors.
All original parameters lie below the new binder; corresponding
parameters may coincide, and the two scopes need not have equal size. -/
namespace LTF.B.FromTape.OperationIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index

private theorem atNew (m : Nat) (σ : Nat → Nat) :
    atBinder m σ m = 0 := by
  simp [atBinder]

private theorem atOld {m n : Nat} (x : Fin m) (y : Fin n)
    (σ τ : Nat → Nat) (h : σ x.val = τ y.val) :
    atBinder m σ x.val = atBinder n τ y.val := by
  simp only [atBinder,if_neg (Nat.ne_of_lt x.isLt),if_neg (Nat.ne_of_lt y.isLt)]
  exact congrArg (fun k : Nat => k + 1) h

private theorem conjIndices (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') := by
  change conj (indices σ p) (indices σ q) =
    conj (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem exIndices (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (ex m p) = indices τ (ex n q) := by
  change neg (all 0 (neg (indices (atBinder m σ) p))) =
    neg (all 0 (neg (indices (atBinder n τ) q)))
  exact congrArg (fun a : Formula => neg (all 0 (neg a))) h

/-- The literal doubleton matrix, with its one new bound name. -/
theorem doubletonForm {m n : Nat}
    (w x y : Fin m) (w' x' y' : Fin n) (σ τ : Nat → Nat)
    (hw : σ w.val = τ w'.val)
    (hx : σ x.val = τ x'.val)
    (hy : σ y.val = τ y'.val) :
    indices σ (LTF.UD1.GraphForm.db m w.val x.val y.val) =
      indices τ (LTF.UD1.GraphForm.db n w'.val x'.val y'.val) := by
  have aw := atOld w w' σ τ hw
  have ax := atOld x x' σ τ hx
  have ay := atOld y y' σ τ hy
  simp only [LTF.UD1.GraphForm.db,iff,conj,indices,atNew,aw,ax,ay]

/-- The two existential pair names are lifted before applying the
doubleton result. In particular their indices are 1 and 0. -/
theorem orderedPairForm {m n : Nat}
    (w x y : Fin m) (w' x' y' : Fin n) (σ τ : Nat → Nat)
    (hw : σ w.val = τ w'.val)
    (hx : σ x.val = τ x'.val)
    (hy : σ y.val = τ y'.val) :
    indices σ (LTF.UD1.GraphForm.op m w.val x.val y.val) =
      indices τ (LTF.UD1.GraphForm.op n w'.val x'.val y'.val) := by
  let σ₁ := atBinder m σ
  let τ₁ := atBinder n τ
  let σ₂ := atBinder (m+1) σ₁
  let τ₂ := atBinder (n+1) τ₁
  have aw : σ₂ w.val = τ₂ w'.val :=
    atOld w.castSucc w'.castSucc σ₁ τ₁ (atOld w w' σ τ hw)
  have ax : σ₂ x.val = τ₂ x'.val :=
    atOld x.castSucc x'.castSucc σ₁ τ₁ (atOld x x' σ τ hx)
  have ay : σ₂ y.val = τ₂ y'.val :=
    atOld y.castSucc y'.castSucc σ₁ τ₁ (atOld y y' σ τ hy)
  have aa : σ₂ m = τ₂ n :=
    atOld (Fin.last m) (Fin.last n) σ₁ τ₁ (by
      change atBinder m σ m = atBinder n τ n
      rw [atNew,atNew])
  have ab : σ₂ (m+1) = τ₂ (n+1) := by
    simp only [σ₂,τ₂,atNew]
  unfold LTF.UD1.GraphForm.op
  apply exIndices σ τ
  apply exIndices σ₁ τ₁
  apply conjIndices σ₂ τ₂
  · exact doubletonForm (Fin.last m).castSucc
      x.castSucc.castSucc x.castSucc.castSucc
      (Fin.last n).castSucc x'.castSucc.castSucc x'.castSucc.castSucc
      σ₂ τ₂ aa ax ax
  · apply conjIndices σ₂ τ₂
    · exact doubletonForm (Fin.last (m+1))
        x.castSucc.castSucc y.castSucc.castSucc
        (Fin.last (n+1)) x'.castSucc.castSucc y'.castSucc.castSucc
        σ₂ τ₂ ab ax ay
    · exact doubletonForm w.castSucc.castSucc
        (Fin.last m).castSucc (Fin.last (m+1))
        w'.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))
        σ₂ τ₂ aw aa ab

/-- The entry witness is a fresh name on each side. -/
theorem entryForm {m n : Nat}
    (f i a : Fin m) (f' i' a' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val)
    (hi : σ i.val = τ i'.val)
    (ha : σ a.val = τ a'.val) :
    indices σ (LTF.UD1.GraphForm.entry m f.val i.val a.val) =
      indices τ (LTF.UD1.GraphForm.entry n f'.val i'.val a'.val) := by
  let σ₁ := atBinder m σ
  let τ₁ := atBinder n τ
  have af : σ₁ f.val = τ₁ f'.val := atOld f f' σ τ hf
  have ai : σ₁ i.val = τ₁ i'.val := atOld i i' σ τ hi
  have aa : σ₁ a.val = τ₁ a'.val := atOld a a' σ τ ha
  have aw : σ₁ m = τ₁ n := by simp only [σ₁,τ₁,atNew]
  unfold LTF.UD1.GraphForm.entry
  apply exIndices σ τ
  apply conjIndices σ₁ τ₁
  · change mem (σ₁ m) (σ₁ f.val) = mem (τ₁ n) (τ₁ f'.val)
    rw [aw,af]
  · exact orderedPairForm (Fin.last m) i.castSucc a.castSucc
      (Fin.last n) i'.castSucc a'.castSucc σ₁ τ₁ aw ai aa

/-- Exact scoped doubleton constructor, without a syntax input. -/
theorem doubleton {m n : Nat}
    (w x y : Fin m) (w' x' y' : Fin n) (σ τ : Nat → Nat)
    (hw : σ w.val = τ w'.val)
    (hx : σ x.val = τ x'.val)
    (hy : σ y.val = τ y'.val) :
    indices σ (fromB (LTF.B.ArithGraph.doubleton w x y).body) =
      indices τ (fromB (LTF.B.ArithGraph.doubleton w' x' y').body) := by
  change indices σ (LTF.UD1.GraphForm.db m w.val x.val y.val) =
    indices τ (LTF.UD1.GraphForm.db n w'.val x'.val y'.val)
  exact doubletonForm w x y w' x' y' σ τ hw hx hy

/-- Exact scoped ordered pair constructor, without a syntax input. -/
theorem orderedPair {m n : Nat}
    (w x y : Fin m) (w' x' y' : Fin n) (σ τ : Nat → Nat)
    (hw : σ w.val = τ w'.val)
    (hx : σ x.val = τ x'.val)
    (hy : σ y.val = τ y'.val) :
    indices σ (fromB (LTF.B.ArithGraph.orderedPair w x y).body) =
      indices τ (fromB (LTF.B.ArithGraph.orderedPair w' x' y').body) := by
  change indices σ (LTF.UD1.GraphForm.op m w.val x.val y.val) =
    indices τ (LTF.UD1.GraphForm.op n w'.val x'.val y'.val)
  exact orderedPairForm w x y w' x' y' σ τ hw hx hy

/-- Exact scoped graph-entry constructor. The only equality inputs
are the indices of its three actual free parameters. -/
theorem entry {m n : Nat}
    (f i a : Fin m) (f' i' a' : Fin n) (σ τ : Nat → Nat)
    (hf : σ f.val = τ f'.val)
    (hi : σ i.val = τ i'.val)
    (ha : σ a.val = τ a'.val) :
    indices σ (fromB (LTF.B.ArithGraph.entry f i a).body) =
      indices τ (fromB (LTF.B.ArithGraph.entry f' i' a').body) := by
  change indices σ (LTF.UD1.GraphForm.entry m f.val i.val a.val) =
    indices τ (LTF.UD1.GraphForm.entry n f'.val i'.val a'.val)
  exact entryForm f i a f' i' a' σ τ hf hi ha

#print axioms doubleton
#print axioms orderedPair
#print axioms entry
end LTF.B.FromTape.OperationIndex
