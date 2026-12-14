import LTF.EXPORT.SchemeBodyNormalOrder
import LTF.EXPORT.SchemeBodyNormalFunction
import LTF.B.FromTape.WitnessNormalStageIndex

/-! Read the actual independent builder through the shared constructor syntax. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev rankRule := LTF.B.FromTape.Body.Normal.Indexed.rankRule
abbrev stage := LTF.B.FromTape.Body.Normal.Indexed.stage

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

#print axioms stageRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
