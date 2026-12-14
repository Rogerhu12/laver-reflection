import LTF.TOP3.NameOrderCore
import LTF.B.Translate

/-! Arithmetic graph codes keep the initial slot numbers even
when two of the three input names coincide. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
variable {M : Type} [Ops M] [IsPA M] {m : Nat}

theorem labelConj (a b : B.ArithGraph.Scoped m) :
    (num (B.ArithGraph.conj a b).body.code : M) =
      Command.conj (num a.body.code) (num b.body.code) := by
  simp only [B.ArithGraph.conj,B.ArithGraph.neg,B.ArithGraph.arr,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    <;> rfl

theorem labelExists (a : B.ArithGraph.Scoped (m+1)) :
    (num (B.ArithGraph.existsF a).body.code : M) = existsC (num m) (num a.body.code) := by
  simp only [B.ArithGraph.existsF,B.ArithGraph.neg,B.ArithGraph.univ,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    <;> rfl

theorem labelMem (i j : Fin m) :
    (num (B.ArithGraph.mem i j).body.code : M) = holds (num i.val) (num j.val) := by
  simp only [B.ArithGraph.mem,B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons]
    <;> rfl

theorem labelDouble (i j k : Fin m) :
    (num (B.ArithGraph.doubleton i j k).body.code : M) =
      doubleAt (num j.val) (num k.val) (num i.val) (num m) := by
  simp only [B.ArithGraph.doubleton,B.ArithGraph.univ,B.ArithGraph.equivF,B.ArithGraph.conj,B.ArithGraph.arr,B.ArithGraph.neg,
    B.ArithGraph.disj,B.ArithGraph.mem,B.ArithGraph.eq,B.Fm.code,B.node,B.encList,
    id_eq,B.HeadCheck.numCons] <;> rfl

theorem labelOrdered (i j k : Fin m) :
    (num (B.ArithGraph.orderedPair i j k).body.code : M) = orderedCode
      (num i.val) (num j.val) (num k.val) (num m) (num (m+1)) (num (m+2)) := by
  simp only [B.ArithGraph.orderedPair,labelExists,labelConj,labelDouble] <;> rfl

theorem labelEntry (i j k : Fin m) :
    (num (B.ArithGraph.entry i j k).body.code : M) = entryCode
      (num i.val) (num j.val) (num k.val) (num m) (num (m+1))
      (num (m+2)) (num (m+3)) := by
  simp only [B.ArithGraph.entry,labelExists,labelConj,labelMem,labelOrdered] <;> rfl

theorem spareSlots (i j k : Fin m) :
    Spare (num i.val : M) (num j.val) (num k.val) (num m) (num (m+1)) (num (m+2)) := by
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  constructor <;> apply ne <;> omega

#print axioms labelEntry
end LTF.TOP3.Command.Names
