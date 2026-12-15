import LTF.B.FromTape.WitnessNormalOrderIndex
import LTF.B.FromTape.WitnessNormalFunctionIndex

/-! Constructor comparisons for the hierarchy rule and its graph. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices)

def rankRule (f i a n : Nat) :=
  all n (iff (mem n a)
    (ex (n+1) (conj (mem (n+1) i)
      (ex (n+2) (conj (entry f (n+1) (n+2) (n+3))
        (subset n (n+2) (n+3)))))))

def stage (l v n : Nat) :=
  ex n (ex (n+1) (conj (successor l n (n+2))
    (conj (function (n+1) n (n+2)) (conj (entry (n+1) l v (n+2))
      (all (n+2) (all (n+3) (imp (entry (n+1) (n+2) (n+3) (n+4))
        (rankRule (n+1) (n+2) (n+3) (n+4)))))))))

private def rankBuilder {f i a : T} (F : Name f) (K : Name i) (A : Name a) :=
  kit.univ fun _ X =>
    let p := kit.mem X A
    let q := kit.exist fun _ J =>
      kit.conj (kit.mem J K) (kit.exist fun _ B =>
        kit.conj (kit.entry F J B) (kit.onS X fun _ Y => kit.mem Y B))
    kit.conj (kit.arr p q) (kit.arr q p)

private theorem rankRead {f i a : T} (F : Name f) (K : Name i) (A : Name a)
    (j : T) (J : Name j) :
    (rankBuilder F K A j J).val = rankRule F.val K.val A.val J.val := by
  let j1 := inc j
  let j2 := inc j1
  let j3 := inc j2
  let J1 : Name j1 := next J
  let J2 : Name j2 := next J1
  let J3 : Name j3 := next J2
  change all J.val (iff (mem J.val A.val)
    (ex (J.val+1) (conj (mem (J.val+1) K.val)
      (ex (J.val+2) (conj (kit.entry F J1 J2 j3 J3).val
        (kit.onS J (fun _ Y => kit.mem Y J2) j3 J3).val))))) = _
  rw [entryRead,subsetRead]
  rfl

theorem stageRead {l v : T} (L : Name l) (V : Name v) (i : T) (I : Name i) :
    (kit.stage L V i I).val = stage L.val V.val I.val := by
  let i1 := inc i
  let i2 := inc i1
  let i3 := inc i2
  let i4 := inc i3
  let I1 : Name i1 := next I
  let I2 : Name i2 := next I1
  let I3 : Name i3 := next I2
  let I4 : Name i4 := next I3
  change ex I.val (ex (I.val+1) (conj (kit.succ L I i2 I2).val
    (conj (kit.func I1 I i2 I2).val (conj (kit.entry I1 L V i2 I2).val
      (all (I.val+2) (all (I.val+3) (imp (kit.entry I1 I2 I3 i4 I4).val
        (rankBuilder I1 I2 I3 i4 I4).val))))))) = _
  rw [successorRead,functionRead,entryRead,entryRead,rankRead]
  rfl

theorem rankRuleIndices {σ τ : Nat → Nat} {f i a f' i' a' n m : Nat}
    (hf : f < n) (hi : i < n) (ha : a < n)
    (hf' : f' < m) (hi' : i' < m) (ha' : a' < m)
    (sameF : σ f = τ f') (sameI : σ i = τ i') (sameA : σ a = τ a') :
    indices σ (rankRule f i a n) = indices τ (rankRule f' i' a' m) := by
  unfold rankRule
  apply allIndices
  apply iffIndices
  · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt ha ha' sameA 1)
  · apply exIndices
    apply conjIndices
    · exact memIndices (freshAt n m σ τ 2 1 (by decide)) (oldAt hi hi' sameI 2)
    · apply exIndices
      apply conjIndices
      · exact entryIndices
          (f := f) (x := n+1) (y := n+2) (f' := f') (x' := m+1) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hf hf' sameF 3)
          (freshAt n m σ τ 3 1 (by decide))
          (freshAt n m σ τ 3 2 (by decide))
      · exact subsetIndices
          (a := n) (b := n+2) (c := m) (d := m+2) (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 3 0 (by decide))
          (freshAt n m σ τ 3 2 (by decide))

theorem stageIndices {σ τ : Nat → Nat} {l v l' v' n m : Nat}
    (hl : l < n) (hv : v < n) (hl' : l' < m) (hv' : v' < m)
    (sameL : σ l = τ l') (sameV : σ v = τ v') :
    indices σ (stage l v n) = indices τ (stage l' v' m) := by
  unfold stage
  apply exIndices
  apply exIndices
  apply conjIndices
  · exact successorIndices
      (a := l) (b := n) (c := l') (d := m) (n := n+2) (m := m+2)
      (by omega) (by omega) (by omega) (by omega)
      (oldAt hl hl' sameL 2) (freshAt n m σ τ 2 0 (by decide))
  · apply conjIndices
    · exact functionIndices
        (f := n+1) (d := n) (f' := m+1) (d' := m) (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 2 1 (by decide)) (freshAt n m σ τ 2 0 (by decide))
    · apply conjIndices
      · exact entryIndices
          (f := n+1) (x := l) (y := v) (f' := m+1) (x' := l') (y' := v')
          (n := n+2) (m := m+2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (freshAt n m σ τ 2 1 (by decide))
          (oldAt hl hl' sameL 2) (oldAt hv hv' sameV 2)
      · apply allIndices
        apply allIndices
        apply impIndices
        · exact entryIndices
            (f := n+1) (x := n+2) (y := n+3)
            (f' := m+1) (x' := m+2) (y' := m+3) (n := n+4) (m := m+4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 4 1 (by decide))
            (freshAt n m σ τ 4 2 (by decide))
            (freshAt n m σ τ 4 3 (by decide))
        · exact rankRuleIndices
            (f := n+1) (i := n+2) (a := n+3)
            (f' := m+1) (i' := m+2) (a' := m+3) (n := n+4) (m := m+4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 4 1 (by decide))
            (freshAt n m σ τ 4 2 (by decide))
            (freshAt n m σ τ 4 3 (by decide))

#print axioms stageRead
#print axioms stageIndices
end LTF.B.FromTape.Body.Normal.Indexed
