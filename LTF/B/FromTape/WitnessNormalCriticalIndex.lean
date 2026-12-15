import LTF.B.FromTape.WitnessNormalOrderIndex
import LTF.B.FromTape.WitnessNormalFunctionIndex

/-! The critical-sequence builder is compared through its point,
initial-entry and one-step constructors. -/
namespace LTF.B.FromTape.Body.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices)

def movedPoint (e a n : Nat) :=
  conj (ordinal a n) (conj (neg (entry e a a n))
    (all n (imp (mem n a) (entry e n n (n+1)))))

def initialCritical (e u n : Nat) :=
  ex n (ex (n+1) (conj (empty n (n+2))
    (conj (entry u n (n+1) (n+2)) (movedPoint e (n+1) (n+2)))))

def iterateCritical (u e i n : Nat) :=
  ex n (ex (n+1) (ex (n+2) (conj (successor i n (n+3))
    (conj (entry u i (n+1) (n+3))
      (conj (entry u n (n+2) (n+3)) (entry e (n+1) (n+2) (n+3)))))))

def critical (e l k n : Nat) :=
  ex n (ex (n+1) (conj (successor k n (n+2))
    (conj (mapping (n+1) n l (n+2)) (conj (initialCritical e (n+1) (n+2))
      (all (n+2) (imp (mem (n+2) k)
        (iterateCritical (n+1) e (n+2) (n+3))))))))

private def movedBuilder {e a : T} (E : Name e) (A : Name a) :=
  kit.conj (kit.ord A) (kit.conj (kit.neg (kit.entry E A A))
    (kit.onS A fun _ B => kit.entry E B B))

private def initialBuilder {e u : T} (E : Name e) (U : Name u) :=
  kit.exist fun _ O => kit.exist fun _ A =>
    kit.conj (kit.fin 0 O) (kit.conj (kit.entry U O A) (movedBuilder E A))

private def iterateBuilder {u e i : T} (U : Name u) (E : Name e) (K : Name i) :=
  kit.exist fun _ J => kit.exist fun _ X => kit.exist fun _ Y =>
    kit.conj (kit.succ K J) (kit.conj (kit.entry U K X)
      (kit.conj (kit.entry U J Y) (kit.entry E X Y)))

private theorem movedRead {e a : T} (E : Name e) (A : Name a)
    (i : T) (I : Name i) :
    (movedBuilder E A i I).val = movedPoint E.val A.val I.val := by
  change conj (kit.ord A i I).val (conj (neg (kit.entry E A A i I).val)
    (all I.val (imp (mem I.val A.val) (kit.entry E I I (inc i) (next I)).val))) = _
  rw [ordinalRead,entryRead,entryRead]
  rfl

private theorem initialRead {e u : T} (E : Name e) (U : Name u)
    (i : T) (I : Name i) :
    (initialBuilder E U i I).val = initialCritical E.val U.val I.val := by
  let i1 := inc i
  let i2 := inc i1
  let I1 : Name i1 := next I
  let I2 : Name i2 := next I1
  change ex I.val (ex (I.val+1) (conj (kit.fin 0 I i2 I2).val
    (conj (kit.entry U I I1 i2 I2).val (movedBuilder E I1 i2 I2).val))) = _
  rw [emptyRead,entryRead,movedRead]
  rfl

private theorem iterateRead {u e k : T} (U : Name u) (E : Name e) (K : Name k)
    (i : T) (I : Name i) :
    (iterateBuilder U E K i I).val = iterateCritical U.val E.val K.val I.val := by
  let i1 := inc i
  let i2 := inc i1
  let i3 := inc i2
  let I1 : Name i1 := next I
  let I2 : Name i2 := next I1
  let I3 : Name i3 := next I2
  change ex I.val (ex (I.val+1) (ex (I.val+2) (conj (kit.succ K I i3 I3).val
    (conj (kit.entry U K I1 i3 I3).val
      (conj (kit.entry U I I2 i3 I3).val (kit.entry E I1 I2 i3 I3).val))))) = _
  simp only [successorRead,entryRead]
  rfl

theorem criticalRead {e l k : T} (E : Name e) (L : Name l) (K : Name k)
    (i : T) (I : Name i) :
    (kit.crit E L K i I).val = critical E.val L.val K.val I.val := by
  let i1 := inc i
  let i2 := inc i1
  let i3 := inc i2
  let I1 : Name i1 := next I
  let I2 : Name i2 := next I1
  let I3 : Name i3 := next I2
  change ex I.val (ex (I.val+1) (conj (kit.succ K I i2 I2).val
    (conj (kit.map I1 I L i2 I2).val (conj (initialBuilder E I1 i2 I2).val
      (all (I.val+2) (imp (mem (I.val+2) K.val)
        (iterateBuilder I1 E I2 i3 I3).val)))))) = _
  rw [successorRead,mappingRead,initialRead,iterateRead]
  rfl

theorem movedPointIndices {σ τ : Nat → Nat} {e a e' a' n m : Nat}
    (he : e < n) (ha : a < n) (he' : e' < m) (ha' : a' < m)
    (sameE : σ e = τ e') (sameA : σ a = τ a') :
    indices σ (movedPoint e a n) = indices τ (movedPoint e' a' m) := by
  unfold movedPoint
  apply conjIndices
  · exact ordinalIndices ha ha' sameA
  · apply conjIndices
    · exact negIndices (entryIndices he ha ha he' ha' ha' sameE sameA sameA)
    · apply allIndices
      apply impIndices
      · exact memIndices (freshAt n m σ τ 1 0 (by decide)) (oldAt ha ha' sameA 1)
      · exact entryIndices
          (f := e) (x := n) (y := n) (f' := e') (x' := m) (y' := m)
          (n := n+1) (m := m+1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt he he' sameE 1)
          (freshAt n m σ τ 1 0 (by decide)) (freshAt n m σ τ 1 0 (by decide))

theorem initialCriticalIndices {σ τ : Nat → Nat} {e u e' u' n m : Nat}
    (he : e < n) (hu : u < n) (he' : e' < m) (hu' : u' < m)
    (sameE : σ e = τ e') (sameU : σ u = τ u') :
    indices σ (initialCritical e u n) = indices τ (initialCritical e' u' m) := by
  unfold initialCritical
  apply exIndices
  apply exIndices
  apply conjIndices
  · exact emptyIndices (by omega) (by omega) (freshAt n m σ τ 2 0 (by decide))
  · apply conjIndices
    · exact entryIndices
        (f := u) (x := n) (y := n+1) (f' := u') (x' := m) (y' := m+1)
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hu hu' sameU 2)
        (freshAt n m σ τ 2 0 (by decide)) (freshAt n m σ τ 2 1 (by decide))
    · exact movedPointIndices
        (e := e) (a := n+1) (e' := e') (a' := m+1) (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega)
        (oldAt he he' sameE 2) (freshAt n m σ τ 2 1 (by decide))

theorem iterateCriticalIndices {σ τ : Nat → Nat} {u e i u' e' i' n m : Nat}
    (hu : u < n) (he : e < n) (hi : i < n)
    (hu' : u' < m) (he' : e' < m) (hi' : i' < m)
    (sameU : σ u = τ u') (sameE : σ e = τ e') (sameI : σ i = τ i') :
    indices σ (iterateCritical u e i n) = indices τ (iterateCritical u' e' i' m) := by
  unfold iterateCritical
  apply exIndices
  apply exIndices
  apply exIndices
  apply conjIndices
  · exact successorIndices
      (a := i) (b := n) (c := i') (d := m) (n := n+3) (m := m+3)
      (by omega) (by omega) (by omega) (by omega)
      (oldAt hi hi' sameI 3) (freshAt n m σ τ 3 0 (by decide))
  · apply conjIndices
    · exact entryIndices
        (f := u) (x := i) (y := n+1) (f' := u') (x' := i') (y' := m+1)
        (n := n+3) (m := m+3)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (oldAt hu hu' sameU 3) (oldAt hi hi' sameI 3)
        (freshAt n m σ τ 3 1 (by decide))
    · apply conjIndices
      · exact entryIndices
          (f := u) (x := n) (y := n+2) (f' := u') (x' := m) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt hu hu' sameU 3)
          (freshAt n m σ τ 3 0 (by decide)) (freshAt n m σ τ 3 2 (by decide))
      · exact entryIndices
          (f := e) (x := n+1) (y := n+2) (f' := e') (x' := m+1) (y' := m+2)
          (n := n+3) (m := m+3)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (oldAt he he' sameE 3)
          (freshAt n m σ τ 3 1 (by decide)) (freshAt n m σ τ 3 2 (by decide))

theorem criticalIndices {σ τ : Nat → Nat} {e l k e' l' k' n m : Nat}
    (he : e < n) (hl : l < n) (hk : k < n)
    (he' : e' < m) (hl' : l' < m) (hk' : k' < m)
    (sameE : σ e = τ e') (sameL : σ l = τ l') (sameK : σ k = τ k') :
    indices σ (critical e l k n) = indices τ (critical e' l' k' m) := by
  unfold critical
  apply exIndices
  apply exIndices
  apply conjIndices
  · exact successorIndices
      (a := k) (b := n) (c := k') (d := m) (n := n+2) (m := m+2)
      (by omega) (by omega) (by omega) (by omega)
      (oldAt hk hk' sameK 2) (freshAt n m σ τ 2 0 (by decide))
  · apply conjIndices
    · exact mappingIndices
        (f := n+1) (d := n) (r := l) (f' := m+1) (d' := m) (r' := l')
        (n := n+2) (m := m+2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (freshAt n m σ τ 2 1 (by decide)) (freshAt n m σ τ 2 0 (by decide))
        (oldAt hl hl' sameL 2)
    · apply conjIndices
      · exact initialCriticalIndices
          (e := e) (u := n+1) (e' := e') (u' := m+1) (n := n+2) (m := m+2)
          (by omega) (by omega) (by omega) (by omega)
          (oldAt he he' sameE 2) (freshAt n m σ τ 2 1 (by decide))
      · apply allIndices
        apply impIndices
        · exact memIndices (freshAt n m σ τ 3 2 (by decide)) (oldAt hk hk' sameK 3)
        · exact iterateCriticalIndices
            (u := n+1) (e := e) (i := n+2) (u' := m+1) (e' := e') (i' := m+2)
            (n := n+3) (m := m+3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (freshAt n m σ τ 3 1 (by decide)) (oldAt he he' sameE 3)
            (freshAt n m σ τ 3 2 (by decide))

#print axioms criticalRead
#print axioms criticalIndices
end LTF.B.FromTape.Body.Normal.Indexed
