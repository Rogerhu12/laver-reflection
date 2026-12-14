import LTF.EXPORT.SchemeBodyNormal
import LTF.B.FromTape.WitnessNormalIndex
import LTF.EXPORT.SharedIndexRename

/-! The independent reifier uses the same explicit normal Formula
constructors. Only the reading bridges are specific to this builder;
the bound-name index proofs are shared with the import direction. -/
namespace LTF.EXPORT.SchemeCode.Normal.Indexed
open LaverReflection (T N inc)
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev empty := LTF.B.FromTape.Body.Normal.Indexed.empty
abbrev successor := LTF.B.FromTape.Body.Normal.Indexed.successor
abbrev inductiveSet := LTF.B.FromTape.Body.Normal.Indexed.inductiveSet
abbrev natural := LTF.B.FromTape.Body.Normal.Indexed.natural
abbrev omega := LTF.B.FromTape.Body.Normal.Indexed.omega

theorem emptyRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.fin 0 A i I).val = empty A.val I.val := rfl

theorem successorRead {a b : T} (A : Name a) (B : Name b)
    (i : T) (I : Name i) :
    (kit.succ A B i I).val = successor A.val B.val I.val := rfl

theorem inductiveRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.ind A i I).val = inductiveSet A.val I.val := by
  change conj (ex I.val (conj (mem I.val A.val) (empty I.val (I.val+1))))
    (all I.val (imp (mem I.val A.val)
      (ex (I.val+1) (conj (mem (I.val+1) A.val)
        (kit.succ I (next I) (inc (inc i)) (next (next I))).val)))) = _
  rw [successorRead]
  rfl

theorem naturalRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.natural A i I).val = natural A.val I.val := by
  change all I.val (imp (kit.ind I (inc i) (next I)).val
    (mem A.val I.val)) = _
  rw [inductiveRead]
  rfl

theorem omegaRead {a : T} (A : Name a) (i : T) (I : Name i) :
    (kit.omegaSet A i I).val = omega A.val I.val := by
  change all I.val (iff (mem I.val A.val)
    (kit.natural I (inc i) (next I)).val) = _
  rw [naturalRead]
  rfl

#print axioms omegaRead
end LTF.EXPORT.SchemeCode.Normal.Indexed
