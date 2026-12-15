import LTF.B.FromTape.GraphTemplateSyntax

/-! Alpha indices for the actual independent arithmetic graphs.
Each free argument lies below its own allocator, and corresponding
free arguments have equal images. No injectivity or distinctness
between the arguments is assumed. -/
namespace LTF.B.FromTape.GraphTemplateIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)
open LTF.B.FromTape.Body.Normal.Indexed
  (under oldAt freshAt eqIndices memIndices conjIndices impIndices
   allIndices exIndices emptyIndices successorIndices entryIndices functionIndices)
open GraphTemplateSyntax (one initial rows shell addition multiplication exponentiation)

private theorem oneNames {σ τ : Nat → Nat} {x x' n m : Nat}
    (hx : x < n) (hx' : x' < m) (same : σ x = τ x') :
    indices σ (one x n) = indices τ (one x' m) := by
  unfold one
  apply exIndices
  apply conjIndices
  · exact emptyIndices (by omega) (by omega)
      (freshAt n m σ τ 1 0 (by decide))
  · exact successorIndices (by omega) (by omega) (by omega) (by omega)
      (freshAt n m σ τ 1 0 (by decide)) (oldAt hx hx' same 1)

private theorem initialNames {σ τ : Nat → Nat} {f o f' o' n m : Nat}
    {base base' : Formula}
    (hf : f < n) (ho : o < n) (hf' : f' < m) (ho' : o' < m)
    (sameF : σ f = τ f') (sameO : σ o = τ o')
    (next : indices (atBinder n σ) base = indices (atBinder m τ) base') :
    indices σ (initial n f o base) = indices τ (initial m f' o' base') := by
  unfold initial
  apply exIndices
  apply conjIndices
  · exact next
  · exact entryIndices (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (oldAt hf hf' sameF 1) (oldAt ho ho' sameO 1)
      (freshAt n m σ τ 1 0 (by decide))

private theorem rowsNames {σ τ : Nat → Nat} {f y f' y' n m : Nat}
    {next next' : Formula}
    (hf : f < n) (hy : y < n) (hf' : f' < m) (hy' : y' < m)
    (sameF : σ f = τ f') (sameY : σ y = τ y')
    (child : indices (under n σ 4) next = indices (under m τ 4) next') :
    indices σ (rows n f y next) = indices τ (rows m f' y' next') := by
  unfold rows
  apply allIndices
  apply impIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt hy hy' sameY 1)
  · apply exIndices
    apply exIndices
    apply exIndices
    apply conjIndices
    · exact successorIndices (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 4 0 (by decide)) (freshAt n m σ τ 4 1 (by decide))
    · apply conjIndices
      · exact entryIndices (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
          (oldAt hf hf' sameF 4) (freshAt n m σ τ 4 0 (by decide))
          (freshAt n m σ τ 4 2 (by decide))
      · apply conjIndices
        · exact entryIndices (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (oldAt hf hf' sameF 4) (freshAt n m σ τ 4 1 (by decide))
            (freshAt n m σ τ 4 3 (by decide))
        · exact child

private theorem shellNames {σ τ : Nat → Nat} {y z y' z' n m : Nat}
    {base next base' next' : Formula}
    (hy : y < n) (hz : z < n) (hy' : y' < m) (hz' : z' < m)
    (sameY : σ y = τ y') (sameZ : σ z = τ z')
    (start : indices (under n σ 4) base = indices (under m τ 4) base')
    (step : indices (under n σ 7) next = indices (under m τ 7) next') :
    indices σ (shell n y z base next) =
      indices τ (shell m y' z' base' next') := by
  unfold shell
  apply exIndices
  apply exIndices
  apply exIndices
  apply conjIndices
  · exact successorIndices (by omega) (by omega) (by omega) (by omega)
      (oldAt hy hy' sameY 3) (freshAt n m σ τ 3 0 (by decide))
  · apply conjIndices
    · exact functionIndices (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 3 1 (by decide)) (freshAt n m σ τ 3 0 (by decide))
    · apply conjIndices
      · exact emptyIndices (by omega) (by omega) (freshAt n m σ τ 3 2 (by decide))
      · apply conjIndices
        · exact initialNames (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 3 1 (by decide))
            (freshAt n m σ τ 3 2 (by decide)) start
        · apply conjIndices
          · exact entryIndices (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
              (freshAt n m σ τ 3 1 (by decide))
              (oldAt hy hy' sameY 3) (oldAt hz hz' sameZ 3)
          · exact rowsNames (by omega) (by omega) (by omega) (by omega)
              (freshAt n m σ τ 3 1 (by decide))
              (oldAt hy hy' sameY 3) step

private theorem additionNames {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (addition n x y z) = indices τ (addition m x' y' z') := by
  unfold addition
  apply shellNames hy hz hy' hz' sameY sameZ
  · exact eqIndices (oldAt hx hx' sameX 4) (freshAt n m σ τ 4 3 (by decide))
  · exact successorIndices (by omega) (by omega) (by omega) (by omega)
      (freshAt n m σ τ 7 5 (by decide)) (freshAt n m σ τ 7 6 (by decide))

private theorem multiplicationNames {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (multiplication n x y z) =
      indices τ (multiplication m x' y' z') := by
  unfold multiplication
  apply shellNames hy hz hy' hz' sameY sameZ
  · exact emptyIndices (by omega) (by omega) (freshAt n m σ τ 4 3 (by decide))
  · exact additionNames (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (freshAt n m σ τ 7 5 (by decide)) (oldAt hx hx' sameX 7)
      (freshAt n m σ τ 7 6 (by decide))

private theorem exponentiationNames {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (exponentiation n x y z) =
      indices τ (exponentiation m x' y' z') := by
  unfold exponentiation
  apply shellNames hy hz hy' hz' sameY sameZ
  · exact oneNames (by omega) (by omega) (freshAt n m σ τ 4 3 (by decide))
  · exact multiplicationNames (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (freshAt n m σ τ 7 5 (by decide)) (oldAt hx hx' sameX 7)
      (freshAt n m σ τ 7 6 (by decide))

theorem natZIndices {σ τ : Nat → Nat} {x x' n m : Nat}
    (hx : x < n) (hx' : x' < m) (same : σ x = τ x') :
    indices σ (fromB (GraphTemplate.natZ x n)) =
      indices τ (fromB (GraphTemplate.natZ x' m)) :=
  (congrArg (indices σ) (GraphTemplateSyntax.naturalEq x n)).trans
    ((Body.Normal.Indexed.naturalIndices hx hx' same).trans
      (congrArg (indices τ) (GraphTemplateSyntax.naturalEq x' m)).symm)

theorem addZIndices {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (fromB (GraphTemplate.addZ x y z n)) =
      indices τ (fromB (GraphTemplate.addZ x' y' z' m)) :=
  (congrArg (indices σ) (GraphTemplateSyntax.additionEq x y z n)).trans
    ((additionNames hx hy hz hx' hy' hz' sameX sameY sameZ).trans
      (congrArg (indices τ) (GraphTemplateSyntax.additionEq x' y' z' m)).symm)

theorem mulZIndices {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (fromB (GraphTemplate.mulZ x y z n)) =
      indices τ (fromB (GraphTemplate.mulZ x' y' z' m)) :=
  (congrArg (indices σ) (GraphTemplateSyntax.multiplicationEq x y z n)).trans
    ((multiplicationNames hx hy hz hx' hy' hz' sameX sameY sameZ).trans
      (congrArg (indices τ) (GraphTemplateSyntax.multiplicationEq x' y' z' m)).symm)

theorem powZIndices {σ τ : Nat → Nat} {x y z x' y' z' n m : Nat}
    (hx : x < n) (hy : y < n) (hz : z < n)
    (hx' : x' < m) (hy' : y' < m) (hz' : z' < m)
    (sameX : σ x = τ x') (sameY : σ y = τ y') (sameZ : σ z = τ z') :
    indices σ (fromB (GraphTemplate.powZ x y z n)) =
      indices τ (fromB (GraphTemplate.powZ x' y' z' m)) :=
  (congrArg (indices σ) (GraphTemplateSyntax.exponentiationEq x y z n)).trans
    ((exponentiationNames hx hy hz hx' hy' hz' sameX sameY sameZ).trans
      (congrArg (indices τ) (GraphTemplateSyntax.exponentiationEq x' y' z' m)).symm)

#print axioms natZIndices
#print axioms addZIndices
#print axioms mulZIndices
#print axioms powZIndices
end LTF.B.FromTape.GraphTemplateIndex
