import LTF.EXPORT.SchemeBodyNormalOrder
import LTF.EXPORT.SchemeBodyNormalFunction
import LTF.B.FromTape.WitnessNormalCriticalIndex

/-! Read the actual independent builder through the shared constructor syntax. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev movedPoint := LTF.B.FromTape.Body.Normal.Indexed.movedPoint
abbrev initialCritical := LTF.B.FromTape.Body.Normal.Indexed.initialCritical
abbrev iterateCritical := LTF.B.FromTape.Body.Normal.Indexed.iterateCritical
abbrev critical := LTF.B.FromTape.Body.Normal.Indexed.critical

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

#print axioms criticalRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
