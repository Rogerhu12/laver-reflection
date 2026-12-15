import LTF.EXPORT.SchemeBodyNormalIndex
import LTF.B.FromTape.WitnessNormalFunctionIndex

/-! Reading the independent function builder through shared explicit
constructors, including its original uniqueness equation. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev pair := LTF.B.FromTape.Body.Normal.Indexed.pair
abbrev ordered := LTF.B.FromTape.Body.Normal.Indexed.ordered
abbrev entry := LTF.B.FromTape.Body.Normal.Indexed.entry
abbrev functionGraph := LTF.B.FromTape.Body.Normal.Indexed.functionGraph
abbrev functionSingle := LTF.B.FromTape.Body.Normal.Indexed.functionSingle
abbrev function := LTF.B.FromTape.Body.Normal.Indexed.function
abbrev mappingRange := LTF.B.FromTape.Body.Normal.Indexed.mappingRange
abbrev mapping := LTF.B.FromTape.Body.Normal.Indexed.mapping

theorem pairRead {p x y : T} (P : Name p) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.pr P X Y i I).val = pair P.val X.val Y.val I.val := rfl

theorem orderedRead {p x y : T} (P : Name p) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.op P X Y i I).val = ordered P.val X.val Y.val I.val := by
  change ex I.val (ex (I.val+1)
    (conj (kit.pr I X X (inc (inc i)) (next (next I))).val
      (conj (kit.pr (next I) X Y (inc (inc i)) (next (next I))).val
        (kit.pr P I (next I) (inc (inc i)) (next (next I))).val))) = _
  simp only [pairRead]
  rfl

theorem entryRead {f x y : T} (F : Name f) (X : Name x) (Y : Name y)
    (i : T) (I : Name i) :
    (kit.entry F X Y i I).val = entry F.val X.val Y.val I.val := by
  change ex I.val (conj (mem I.val F.val)
    (kit.op I X Y (inc i) (next I)).val) = _
  rw [orderedRead]
  rfl

theorem functionRead {f d : T} (F : Name f) (D : Name d)
    (i : T) (I : Name i) :
    (kit.func F D i I).val = function F.val D.val I.val := by
  change conj
    (all I.val (imp (mem I.val F.val)
      (ex (I.val+1) (conj (mem (I.val+1) D.val)
        (ex (I.val+2)
          (kit.op I (next I) (next (next I))
            (inc (inc (inc i))) (next (next (next I)))).val)))))
    (all I.val (imp (mem I.val D.val)
      (ex (I.val+1) (conj
        (kit.entry F I (next I) (inc (inc i)) (next (next I))).val
        (all (I.val+2) (imp
          (kit.entry F I (next (next I))
            (inc (inc (inc i))) (next (next (next I)))).val
          (eq (I.val+1) (I.val+2)))))))) = _
  simp only [orderedRead,entryRead]
  rfl

theorem mappingRead {f d r : T} (F : Name f) (D : Name d) (R : Name r)
    (i : T) (I : Name i) :
    (kit.map F D R i I).val = mapping F.val D.val R.val I.val := by
  change conj (kit.func F D i I).val
    (all I.val (all (I.val+1) (imp
      (kit.entry F I (next I) (inc (inc i)) (next (next I))).val
      (mem (I.val+1) R.val)))) = _
  rw [functionRead,entryRead]
  rfl

#print axioms entryRead
#print axioms functionRead
#print axioms mappingRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
