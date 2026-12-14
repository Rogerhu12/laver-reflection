import LTF.RULES.InstNorm

/-! Protected standard formulas have unique normalization preimages
when the value at name zero occurs at no other name. This is stronger
than being fixed by normalization and needs the stated valuation
hypothesis. -/
namespace LTF.RULES.NormRigid
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open InstNorm (Protected)

variable {M : Type} [Ops M] [IsPA M]
variable {u v e c x : M}

def Isolated (e : M) := ∀ i, Aliases.Same e i (num 0) → i = num 0

theorem single (different : x ≠ num 1) : Isolated (pair x (num 0)) := by
  intro i same
  obtain ⟨z,hi,hz⟩ := same
  have atZero : z = x := Diagonal.unique hz (Assignment.first _ _)
  rcases zero_or_succ i with eq | ⟨j,rfl⟩
  · exact eq
  · have old := (Assignment.tail x (num 0) j z).mp hi
    have atDefault : z = num 1 := Diagonal.unique old (Assignment.nilValue _)
    exact (different (atZero.symm.trans atDefault)).elim

private theorem rigidAlias {j : Nat} {i : M} (isolated : Isolated e)
    (held : j = 0 ∨ bit u (num j)) (first : Aliases.First u e i (num j)) :
    i = num j := by
  rcases first.1 with eq | ⟨_,no,same⟩
  · exact eq
  · rcases held with rfl | hit
    · exact isolated i same
    · exact (no hit).elim

private theorem under {i : Nat} {a : B.Fm}
    (held : Protected u (.all i a)) (add : Aliases.Adds u (num i) v) :
    Protected v a := by
  intro j free
  by_cases eq : j = i
  · exact .inr ((add (num j)).mpr (.inr (congrArg (fun k : Nat => (num k : M)) eq)))
  · have old := held j (by simp [B.Fm.free,eq,free])
    exact old.elim Or.inl (fun hit => .inr ((add (num j)).mpr (.inl hit)))

/-- Even an arbitrary internal source code cannot normalize to this
held target unless it is already that target. -/
theorem preimage (isolated : Isolated e) (a : B.Fm)
    (held : Protected u a) (graph : Norm.Graph u e c (num a.code)) :
    c = num a.code := by
  induction a generalizing u c with
  | eq i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] at graph ⊢
    obtain ⟨t,root,closed⟩ := graph
    rcases closed _ _ _ root with ⟨_,same⟩ |
      ⟨r,s,k,l,⟨fr,fs,⟨source,result⟩ | ⟨source,result⟩⟩ |
        ⟨source,result,child⟩ | ⟨source,result,left,right⟩ | ⟨source,result,add,child⟩⟩
    · exact same
    all_goals try (have clash := num_inj.mp (pair_inj result).1; omega)
    have args := pair_inj (pair_inj result).2
    have tail := (pair_inj args.2).1
    rw [← args.1] at fr
    rw [← tail] at fs
    rw [source,rigidAlias isolated (held i (by simp [B.Fm.free])) fr,
      rigidAlias isolated (held j (by simp [B.Fm.free])) fs]
    rfl
  | mem i j =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] at graph ⊢
    obtain ⟨t,root,closed⟩ := graph
    rcases closed _ _ _ root with ⟨_,same⟩ |
      ⟨r,s,k,l,⟨fr,fs,⟨source,result⟩ | ⟨source,result⟩⟩ |
        ⟨source,result,child⟩ | ⟨source,result,left,right⟩ | ⟨source,result,add,child⟩⟩
    · exact same
    all_goals try (have clash := num_inj.mp (pair_inj result).1; omega)
    have args := pair_inj (pair_inj result).2
    have tail := (pair_inj args.2).1
    rw [← args.1] at fr
    rw [← tail] at fs
    rw [source,rigidAlias isolated (held i (by simp [B.Fm.free])) fr,
      rigidAlias isolated (held j (by simp [B.Fm.free])) fs]
    rfl
  | neg a ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] at graph ⊢
    obtain ⟨t,root,closed⟩ := graph
    rcases closed _ _ _ root with ⟨_,same⟩ |
      ⟨r,s,k,l,⟨fr,fs,⟨source,result⟩ | ⟨source,result⟩⟩ |
        ⟨source,result,child⟩ | ⟨source,result,left,right⟩ | ⟨source,result,add,child⟩⟩
    · exact same
    all_goals try (have clash := num_inj.mp (pair_inj result).1; omega)
    have childEq : num a.code = k := (pair_inj (pair_inj result).2).1
    have childGraph : Norm.Graph u e r (num a.code) := by
      rw [childEq]
      exact ⟨t,child,closed⟩
    have childSame : r = num a.code := by
      apply ih
      · exact fun j free => held j free
      · exact childGraph
    rw [source,childSame]
    rfl
  | imp a b ih jh =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] at graph ⊢
    obtain ⟨t,root,closed⟩ := graph
    rcases closed _ _ _ root with ⟨_,same⟩ |
      ⟨r,s,k,l,⟨fr,fs,⟨source,result⟩ | ⟨source,result⟩⟩ |
        ⟨source,result,child⟩ | ⟨source,result,left,right⟩ | ⟨source,result,add,child⟩⟩
    · exact same
    all_goals try (have clash := num_inj.mp (pair_inj result).1; omega)
    have args := pair_inj (pair_inj result).2
    have tail := (pair_inj args.2).1
    have gl : Norm.Graph u e r (num a.code) := by
      rw [args.1]
      exact ⟨t,left,closed⟩
    have gr : Norm.Graph u e s (num b.code) := by
      rw [tail]
      exact ⟨t,right,closed⟩
    have sameL : r = num a.code := by
      apply ih
      · exact fun j free => held j (by simp [B.Fm.free,free])
      · exact gl
    have sameR : s = num b.code := by
      apply jh
      · exact fun j free => held j (by simp [B.Fm.free,free])
      · exact gr
    rw [source,sameL,sameR]
    rfl
  | all i a ih =>
    simp only [B.Fm.code,B.node,B.encList,id_eq,B.HeadCheck.numCons] at graph ⊢
    obtain ⟨t,root,closed⟩ := graph
    rcases closed _ _ _ root with ⟨_,same⟩ |
      ⟨r,s,k,l,⟨fr,fs,⟨source,result⟩ | ⟨source,result⟩⟩ |
        ⟨source,result,child⟩ | ⟨source,result,left,right⟩ | ⟨source,result,add,child⟩⟩
    · exact same
    all_goals try (have clash := num_inj.mp (pair_inj result).1; omega)
    have args := pair_inj (pair_inj result).2
    have tail := (pair_inj args.2).1
    rw [← args.1] at source add
    have childGraph : Norm.Graph k e s (num a.code) := by
      rw [tail]
      exact ⟨t,child,closed⟩
    have childSame : s = num a.code := by
      apply ih
      · exact under held add
      · exact childGraph
    rw [source,childSame]
    rfl

#print axioms single
#print axioms preimage
end LTF.RULES.NormRigid
