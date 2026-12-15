import LTF.RULES.RankTailEssential
import LTF.RULES.RankTailSyntaxCut
import LTF.RULES.RankTailParentCatalogue

/-! An essential parent has a bounded canonical key even when its
actual source assignment is arbitrarily large.  The normalization
retains the original deletion, actual update, and the same checked
countertable at the fixed child query. -/
namespace LTF.RULES.RankTail.MinimalMask
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h b seedP seedS oldP oldS p s u v c childEnv sourceEnv z x : M}
variable {syntaxBound keys i body degree out : M}

def ParentCounter (syntaxBound childEnv keys u v i body degree sourceEnv : M) :=
  ∃ key a d table,
    lt (atom 4 i body) syntaxBound ∧
    Key.Graph (num 0) sourceEnv (atom 4 i body) key ∧
    Key.Graph (num 0) childEnv (atom 4 i body) key ∧ bit keys key ∧
    RankSlice.Slice u degree a ∧ RankSlice.Slice v degree d ∧
    CheckedTables.Family a d childEnv (S body) table ∧
    ((mark u (atom 4 i body) sourceEnv ∧ ¬ bit table body) ∨
      (mark v (atom 4 i body) sourceEnv ∧ bit table body))

theorem BrokenBody.originalParent
    (broken : BrokenBody h b p s u v i body degree sourceEnv x z)
    (included : Free.Includes u v p s) :
    mark p (atom 4 i body) sourceEnv ∨ mark s (atom 4 i body) sourceEnv :=
  broken.2.2.elim (fun yes => .inl (included.1 _ _ yes.1))
    (fun no => .inr (included.2 _ _ no.1))

/-- No alternative parent or table is chosen after normalization:
the actual original key is read at the child's assignment and
the countertable is exactly the one from BrokenBody.counter. -/
theorem BrokenBody.normalized
    (source : Mask h b p s) (included : Free.Includes u v p s)
    (broken : BrokenBody h b p s u v i body degree sourceEnv x z)
    (needed : Needed degree body z c childEnv)
    (small : lt (atom 4 i body) syntaxBound)
    (catalogue : ParentCatalogue.Code syntaxBound childEnv keys) :
    ParentCounter syntaxBound childEnv keys u v i body degree sourceEnv := by
  have wf : LTF.LA2.Checker.WF body :=
    NormImages.wfAll (source.formed (broken.originalParent included))
  obtain ⟨key,original⟩ := Key.total sourceEnv (atom 4 i body) (num 0)
  have next : Choice.Next sourceEnv i x childEnv := needed.1 ▸ broken.2.1
  have canonical := ParentCatalogue.atChild wf next original
  have selected := catalogue.accept small wf next original
  obtain ⟨a,d,table,left,right,actual,counter⟩ := broken.counter
  exact ⟨key,a,d,table,small,original,canonical,selected,left,right,
    needed.1 ▸ actual,counter⟩

theorem Minimal.parentSmall
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (bounded : SyntaxCut.Bounded syntaxBound oldP oldS)
    (marked : mark p (atom 4 i body) sourceEnv ∨
      mark s (atom 4 i body) sourceEnv) :
    lt (atom 4 i body) syntaxBound := by
  apply bounded.universal
  exact marked.imp (fun hit => minimal.1.2.2.1 _ hit)
    (fun hit => minimal.1.2.2.2 _ hit)

/-- A fixed catalogue, prepared solely from the child assignment and
the seed syntax bound, contains the actual necessary positive-deletion
parent.  The returned witness still records which sign failed. -/
theorem Minimal.positiveParentNormalized
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (bounded : SyntaxCut.Bounded syntaxBound oldP oldS)
    (catalogue : ParentCatalogue.Code syntaxBound childEnv keys)
    (present : mark p c childEnv) (notSeed : ¬ mark seedP c childEnv) :
    ∃ out i body degree sourceEnv x z,
      Erase p (pair c childEnv) out ∧
      BrokenBody h b p s out s i body degree sourceEnv x z ∧
      Needed degree body z c childEnv ∧
      ParentCounter syntaxBound childEnv keys out s i body degree sourceEnv := by
  obtain ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed⟩ :=
    minimal.positiveParent present notSeed
  have included : Free.Includes out s p s :=
    ⟨fun _ _ hit => erased.forget _ hit,fun _ _ hit => hit⟩
  have small := minimal.parentSmall bounded (broken.originalParent included)
  exact ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed,
    BrokenBody.normalized minimal.mask included broken needed small catalogue⟩

theorem Minimal.negativeParentNormalized
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (bounded : SyntaxCut.Bounded syntaxBound oldP oldS)
    (catalogue : ParentCatalogue.Code syntaxBound childEnv keys)
    (present : mark s c childEnv) (notSeed : ¬ mark seedS c childEnv) :
    ∃ out i body degree sourceEnv x z,
      Erase s (pair c childEnv) out ∧
      BrokenBody h b p s p out i body degree sourceEnv x z ∧
      Needed degree body z c childEnv ∧
      ParentCounter syntaxBound childEnv keys p out i body degree sourceEnv := by
  obtain ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed⟩ :=
    minimal.negativeParent present notSeed
  have included : Free.Includes p out p s :=
    ⟨fun _ _ hit => hit,fun _ _ hit => erased.forget _ hit⟩
  have small := minimal.parentSmall bounded (broken.originalParent included)
  exact ⟨out,i,body,degree,sourceEnv,x,z,erased,broken,needed,
    BrokenBody.normalized minimal.mask included broken needed small catalogue⟩

/-- A real finite index for persistence: neither coordinate contains
the parent's possibly unbounded original assignment. -/
theorem ParentCounter.index
    (counter : ParentCounter syntaxBound childEnv keys u v i body degree sourceEnv) :
    ∃ key, lt (pair (atom 4 i body) key) (pair syntaxBound keys) ∧
      Key.Graph (num 0) sourceEnv (atom 4 i body) key ∧
      Key.Graph (num 0) childEnv (atom 4 i body) key ∧ bit keys key := by
  obtain ⟨key,a,d,table,small,original,canonical,selected,left,right,actual,failed⟩ :=
    counter
  exact ⟨key,pair_lt_pair small (Names.bit_lt selected),original,canonical,selected⟩

#print axioms BrokenBody.normalized
#print axioms Minimal.positiveParentNormalized
#print axioms Minimal.negativeParentNormalized
#print axioms ParentCounter.index
end LTF.RULES.RankTail.MinimalMask
