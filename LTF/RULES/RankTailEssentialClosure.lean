import LTF.RULES.RankTailSignedDependency

/-! Every signed assertion in a minimal actual mask is generated
from its original signed seed by essential edges.  The argument
chooses the greatest degree in the finite residual support and
uses its strictly higher necessary parent.  It does not assume
that an arbitrary true table bit is a source assertion. -/
namespace LTF.RULES.RankTail.EssentialGraph
open LTF.A.Model LTF.H6
open Diagonal (atom)
open MinimalMask (Minimal)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s seedP seedS oldP oldS seed reached point c e : M}

theorem Marked.mono (marked : Marked seedP seedS point)
    (included : Free.Includes seedP seedS p s) : Marked p s point := by
  obtain ⟨c,e,kind⟩ := marked
  exact ⟨c,e,kind.elim
    (fun yes => .inl ⟨yes.1,included.1 _ _ yes.2⟩)
    (fun no => .inr ⟨no.1,included.2 _ _ no.2⟩)⟩

theorem Codes.root (code : Codes h b p s seed reached)
    (roots : Roots seedP seedS seed) (included : Free.Includes seedP seedS p s)
    (marked : Marked seedP seedS point) : bit reached point :=
  (code point).mpr (InternalHorn.fromSeed (marked.mono included).small
    ((roots point).mpr marked))

theorem Codes.sound (code : Codes h b p s seed reached)
    (roots : Roots seedP seedS seed) (included : Free.Includes seedP seedS p s)
    (hit : bit reached point) : Marked p s point := by
  apply InternalHorn.invariant (markedDefined p s) (member := (code point).mp hit)
  · intro point small selected
    exact ((roots point).mp selected).mono included
  · intro left right point small rule first second
    obtain ⟨parent,equal,step⟩ := rule
    exact step.childMarked

def Residual (tag p reached out : M) :=
  ∀ c e, mark out c e ↔ mark p c e ∧ ¬ bit reached (pair tag (pair c e))

theorem residual (tag p reached : M) : ∃ out, Residual tag p reached out := by
  let Q := fun point : M => ∃ c e, point = pair c e ∧
    mark p c e ∧ ¬ bit reached (pair tag (pair c e))
  have defined : Definable Q := by
    unfold Definable Q
    repeat' first
      | apply dp_mark
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_not
      | apply dp_and
      | apply dp_ex
  obtain ⟨out,_,matching⟩ := Coded.boundedCode defined p (by
    rintro point ⟨c,e,rfl,hit,_⟩
    exact Names.bit_lt hit)
  refine ⟨out,?_⟩
  intro c e
  change bit out (pair c e) ↔ _
  rw [matching]
  constructor
  · rintro ⟨a,f,equal,hit,missing⟩
    have sameCode : a = c := (pair_inj equal).1.symm
    have sameEnv : f = e := (pair_inj equal).2.symm
    subst a
    subst f
    exact ⟨hit,missing⟩
  · rintro ⟨hit,missing⟩
    exact ⟨c,e,rfl,hit,missing⟩

theorem Codes.complete
    (minimal : Minimal h b seedP seedS oldP oldS p s)
    (roots : Roots seedP seedS seed) (code : Codes h b p s seed reached) :
    ∀ point, Marked p s point → bit reached point := by
  obtain ⟨a,left⟩ := residual (num 0) p reached
  obtain ⟨d,right⟩ := residual (num 1) s reached
  have closed : RankPersistent.Closed (add p s) a d := by
    intro c e hit
    have original : mark p c e ∨ mark s c e :=
      hit.elim (fun yes => .inl ((left c e).mp yes).1)
        (fun no => .inr ((right c e).mp no).1)
    have formed := minimal.mask.formed original
    obtain ⟨degree,rank⟩ := KeyDegree.total c
    exact ⟨formed,degree,rank,lt_of_le_of_lt (KeyDegree.nonincrease formed rank)
      (lt_trans (fst_lt_pair c e) (Dependency.sourceBound original))⟩
  have none : ¬ SeedRanks.Occupied a d := by
    intro occupied
    obtain ⟨degree,largest,small⟩ := SeedRanks.maximum closed occupied
    obtain ⟨c,e,present,rank⟩ := largest.1
    have selected : ∃ point, Point point c e ∧ Marked p s point ∧ ¬ bit reached point := by
      rcases present with yes | no
      · have data := (left c e).mp yes
        exact ⟨plus c e,.inl rfl,⟨c,e,.inl ⟨rfl,data.1⟩⟩,data.2⟩
      · have data := (right c e).mp no
        exact ⟨minus c e,.inr rfl,⟨c,e,.inr ⟨rfl,data.1⟩⟩,data.2⟩
    obtain ⟨point,atPoint,marked,missing⟩ := selected
    have notSeed : ¬ Marked seedP seedS point :=
      fun root => missing (code.root roots minimal.seed root)
    obtain ⟨parent,edge⟩ := parentStep minimal marked notSeed
    have parentMissing : ¬ bit reached parent :=
      fun kept => missing (code.fire edge kept)
    obtain ⟨i,body,parentDegree,sourceEnv,parentRank,higher,kind⟩ :=
      edge.parentAbove atPoint rank
    rcases kind with ⟨equal,parentYes⟩ | ⟨equal,parentNo⟩
    · have badParent : mark a (atom 4 i body) sourceEnv :=
        (left _ _).mpr ⟨parentYes,fun kept => parentMissing (equal.symm ▸ kept)⟩
      exact not_lt_of_le (largest.member (.inl badParent) parentRank) higher
    · have badParent : mark d (atom 4 i body) sourceEnv :=
        (right _ _).mpr ⟨parentNo,fun kept => parentMissing (equal.symm ▸ kept)⟩
      exact not_lt_of_le (largest.member (.inr badParent) parentRank) higher
  intro point marked
  apply Classical.byContradiction
  intro missing
  obtain ⟨c,e,kind⟩ := marked
  rcases kind with ⟨equal,yes⟩ | ⟨equal,no⟩
  · exact none ⟨c,e,.inl ((left c e).mpr
      ⟨yes,fun kept => missing (equal.symm ▸ kept)⟩)⟩
  · exact none ⟨c,e,.inr ((right c e).mpr
      ⟨no,fun kept => missing (equal.symm ▸ kept)⟩)⟩

/-- The constructed internal code contains exactly the original
signed source assertions.  Its derivations use only real essential
deletions and retain the original seed polarity. -/
theorem complete (minimal : Minimal h b seedP seedS oldP oldS p s) :
    ∃ seed reached, Roots seedP seedS seed ∧ Codes h b p s seed reached ∧
      ∀ point, bit reached point ↔ Marked p s point := by
  obtain ⟨seed,roots⟩ := roots seedP seedS
  obtain ⟨reached,code⟩ := construct h b p s seed
  exact ⟨seed,reached,roots,code,fun point =>
    ⟨code.sound roots minimal.seed,Codes.complete minimal roots code point⟩⟩

#print axioms Codes.complete
#print axioms complete
end LTF.RULES.RankTail.EssentialGraph
