import LTF.EXPORT.SchemeBodyNormalIndex
import LTF.B.FromTape.WitnessNormalOrderIndex

/-! Reading bridges for the independent ordinal and limit builders. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev subset := LTF.B.FromTape.Body.Normal.Indexed.subset
abbrev transitive := LTF.B.FromTape.Body.Normal.Indexed.transitive
abbrev ordinal := LTF.B.FromTape.Body.Normal.Indexed.ordinal
abbrev limit := LTF.B.FromTape.Body.Normal.Indexed.limit

theorem subsetRead {a b : T} (A : Name a) (B : Name b)
    (i : T) (I : Name i) :
    (kit.onS A (fun _ X => kit.mem X B) i I).val =
      subset A.val B.val I.val := rfl

theorem transitiveRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.onS A (fun _ X => kit.onS X (fun _ Y => kit.mem Y A)) i I).val =
      transitive A.val I.val := rfl

theorem ordinalRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.ord A i I).val = ordinal A.val I.val := by
  change conj
    (kit.onS A (fun _ X => kit.onS X (fun _ Y => kit.mem Y A)) i I).val
    (conj (all I.val (imp (mem I.val A.val)
      (kit.onS I (fun _ X => kit.onS X (fun _ Y => kit.mem Y I))
        (inc i) (next I)).val))
      (all I.val (imp (mem I.val A.val)
        (all (I.val+1) (imp (mem (I.val+1) A.val)
          (imp (neg (mem I.val (I.val+1)))
            (imp (neg (eq I.val (I.val+1))) (mem (I.val+1) I.val)))))))) = _
  rw [transitiveRead,transitiveRead]
  rfl

theorem limitRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.lim A i I).val = limit A.val I.val := by
  change conj (kit.ord A i I).val (conj (neg (kit.fin 0 A i I).val)
    (all I.val (imp (mem I.val A.val)
      (ex (I.val+1) (conj (mem (I.val+1) A.val) (mem I.val (I.val+1))))))) = _
  rw [ordinalRead,emptyRead]
  rfl

#print axioms ordinalRead
#print axioms limitRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
