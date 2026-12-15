import LTF.RULES.KeyAgreement
import LTF.RULES.KeyRelease
import LTF.H6.Tower

/-! Actual free parameters survive equal value keys. The inverse
lookup is proved by internal source-code induction, including changes
of protection scope beneath binders. A parameter read from a free
occurrence of any same-key alias is therefore permitted by the
original assignment's selector. Bound coordinates and genuinely fresh
instantiation metadata are distinguished explicitly. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Absent)
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {u e f c d key name value : M}

private theorem Index.valueLookup
    (source : Index u e name key) (equal : key = freeKey value) :
    ¬ bit u name ∧ Lookup e name value := by
  rcases source with ⟨_,bound⟩ | ⟨visible,actual,lookup,free⟩
  · exact (disjoint name value (bound.symm.trans equal)).elim
  · have same : actual = value := free_inj (free.symm.trans equal)
    exact ⟨visible,same ▸ lookup⟩

/-- The returned source name is a genuine unprotected free occurrence,
with the same actual lookup value. No relationship between the two
raw variable spellings is assumed. -/
theorem freeLookup
    (formed : WF c)
    (aliasGraph : Graph u f c key) (original : Graph u e d key)
    (visible : ¬ bit u name)
    (free : Runs B.Raw.free (pair name c) (num 1))
    (lookup : Lookup f name value) :
    ∃ other, ¬ bit u other ∧
      Runs B.Raw.free (pair other d) (num 1) ∧ Lookup e other value := by
  let P := fun c => ∀ d u key name value, WF c →
    Graph u f c key → Graph u e d key → ¬ bit u name →
    Runs B.Raw.free (pair name c) (num 1) → Lookup f name value →
      ∃ other, ¬ bit u other ∧
        Runs B.Raw.free (pair other d) (num 1) ∧ Lookup e other value
  have predicate : Definable P := by
    unfold Definable P WF
    repeat' first
      | apply app₄ defGraph
      | apply app₂ (RawRec.runDef (M := M) B.Raw.wf)
      | apply app₂ (RawRec.runDef (M := M) B.Raw.free)
      | apply Assignment.dpLookup
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_not
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  suffices P c from this d u key name value formed aliasGraph original visible free lookup
  apply strong_induction_on c predicate
  intro c ih d u key name value wf aliasGraph original visible free lookup
  obtain ⟨a,b,shape⟩ := RawTree.wfCases wf
  rcases shape with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,wb⟩
  · obtain ⟨leftKey,rightKey,rfl,left,right⟩ := aliasGraph.eq
    obtain ⟨x,y,rfl,sourceLeft,sourceRight⟩ := original.outputEq
    rcases RawTree.freeEqIff.mp free with rfl | rfl
    · have actual := sourceLeft.valueLookup (Index.value visible lookup left)
      exact ⟨x,actual.1,RawTree.freeEqLeft x y,actual.2⟩
    · have actual := sourceRight.valueLookup (Index.value visible lookup right)
      exact ⟨y,actual.1,RawTree.freeEqRight y x,actual.2⟩
  · obtain ⟨leftKey,rightKey,rfl,left,right⟩ := aliasGraph.mem
    obtain ⟨x,y,rfl,sourceLeft,sourceRight⟩ := original.outputMem
    rcases RawTree.freeMemIff.mp free with rfl | rfl
    · have actual := sourceLeft.valueLookup (Index.value visible lookup left)
      exact ⟨x,actual.1,RawTree.freeMemLeft x y,actual.2⟩
    · have actual := sourceRight.valueLookup (Index.value visible lookup right)
      exact ⟨y,actual.1,RawTree.freeMemRight y x,actual.2⟩
  · obtain ⟨childKey,rfl,child⟩ := aliasGraph.neg
    obtain ⟨sourceCode,rfl,sourceChild⟩ := original.outputNeg
    obtain ⟨other,outside,occurs,actual⟩ :=
      ih a (Choice.negSmall a) sourceCode u childKey name value
        wa child sourceChild visible (RawTree.freeNegIff.mp free) lookup
    exact ⟨other,outside,RawTree.freeNeg occurs,actual⟩
  · obtain ⟨leftKey,rightKey,rfl,left,right⟩ := aliasGraph.imp
    obtain ⟨x,y,rfl,sourceLeft,sourceRight⟩ := original.outputImp
    rcases RawTree.freeImpIff.mp free with freeLeft | freeRight
    · obtain ⟨other,outside,occurs,actual⟩ :=
        ih a (Choice.leftSmall 3 a b) x u leftKey name value
          wa left sourceLeft visible freeLeft lookup
      exact ⟨other,outside,RawTree.freeImpLeft occurs,actual⟩
    · obtain ⟨other,outside,occurs,actual⟩ :=
        ih b (Choice.rightSmall 3 a b) y u rightKey name value
          wb right sourceRight visible freeRight lookup
      exact ⟨other,outside,RawTree.freeImpRight occurs,actual⟩
  · obtain ⟨scope,bodyKey,rfl,adds,child⟩ := aliasGraph.all
    obtain ⟨sourceCode,otherScope,rfl,otherAdds,sourceChild⟩ := original.outputAll
    have moved := sourceChild.changeScope
      (fun j => (otherAdds j).trans (adds j).symm)
    obtain ⟨different,freeBody⟩ := RawTree.freeAllIff.mp free
    have visibleBody : ¬ bit scope name := by
      intro hit
      exact ((adds name).mp hit).elim visible (Ne.symm different)
    obtain ⟨other,outside,occurs,actual⟩ :=
      ih b (Choice.rightSmall 4 a b) sourceCode scope bodyKey name value
        wb child moved visibleBody freeBody lookup
    have oldOutside : ¬ bit u other :=
      fun hit => outside ((adds other).mpr (.inl hit))
    have otherDifferent : a ≠ other :=
      fun equal => outside ((adds other).mpr (.inr equal.symm))
    exact ⟨other,oldOutside,RawTree.freeAll otherDifferent occurs,actual⟩

/-- The original lookup pays both parts of Tower's selector: its
numeric bound and domain membership at every admitted height. -/
theorem selectorOfAliasFree {i anchor : M}
    (formed : WF c)
    (aliasGraph : Graph (num 0) f c key)
    (original : Graph (num 0) e d key)
    (free : Runs B.Raw.free (pair name c) (num 1))
    (lookup : Lookup f name value) :
    Choice.chart Tower.selector i anchor e value := by
  obtain ⟨other,_,_,actual⟩ :=
    freeLookup formed aliasGraph original
      (fun hit => not_lt_zero _ (Names.bit_lt hit)) free lookup
  exact Tower.available i anchor e other value actual

theorem absentAtAlias
    (formed : WF c)
    (aliasGraph : Graph (num 0) f c key)
    (original : Graph (num 0) e d key)
    (lookup : Lookup f name value)
    (notOriginal : ∀ other, ¬ Lookup e other value) :
    Absent name c := by
  apply RawTree.absentOfNotFree
  intro free
  obtain ⟨other,_,_,actual⟩ :=
    freeLookup formed aliasGraph original
      (fun hit => not_lt_zero _ (Names.bit_lt hit)) free lookup
  exact notOriginal other actual

/-- If a counter value occurs nowhere in the original assignment,
a lookup supplying it to an aliased universal can only use the bound
name or a name absent from the aliased body. -/
theorem instantiationMetadata {i a : M}
    (formed : WF a)
    (aliasGraph : Graph (num 0) f (atom 4 i a) key)
    (original : Graph (num 0) e d key)
    (lookup : Lookup f name value)
    (notOriginal : ∀ other, ¬ Lookup e other value) :
    name = i ∨ Absent name a := by
  by_cases equal : name = i
  · exact .inl equal
  right
  apply RawTree.absentOfNotFree
  intro free
  have forbidden := absentAtAlias (RawTree.wfAllIntro i formed)
    aliasGraph original lookup notOriginal
  exact RawTree.absentNotFree forbidden (RawTree.freeAll (Ne.symm equal) free)

#print axioms freeLookup
#print axioms selectorOfAliasFree
#print axioms absentAtAlias
#print axioms instantiationMetadata
end LTF.RULES.Key
