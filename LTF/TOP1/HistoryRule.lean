import LTF.TOP1.HistoryRelation

/-! T1-R: verify the original union-of-powerset recursion on the
actual history entries. The subset quantifier is the unrestricted
ambient name quantifier. The outer test object still needs a rank
and a realized row: this is not yet H6.Rank.Stage for all objects. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem historyStageRule {i k a b A x : M}
    (hi : lt (num 0) i)
    (read : G.Reads HistoryRel (historyTag i k) (ord a b) A)
    (tx : Typed x) (shape : HistoryShape x) :
    HistoryRel x A ↔
      ∃ j B, HistoryRel j (ord a b) ∧
        G.Reads HistoryRel (historyTag i k) j B ∧
        ∀ z, HistoryRel z x → HistoryRel z B := by
  obtain ⟨ab,hA⟩ := (historyRead hi).mp read
  have Arow : HistoryRel x A ↔ Cut (ord a b) x :=
    (historyRel_row hA.1).trans (hA.2.2 x)
  constructor
  · intro xA
    obtain ⟨v,hv,va⟩ := Arow.mp xA
    obtain ⟨c,d,rfl⟩ := valueOrd hv
    obtain ⟨B,hB⟩ := stageOfExists c d
    refine ⟨ord c d,B,historyRel_ordinal.mpr va,
      (historyRead hi).mpr ⟨Names.transOrd ab va,hB⟩,?_⟩
    intro z zx
    exact (historyRel_row hB.1).mpr ((hB.2.2 z).mpr
      ((historyRowRanks hv shape).1 z zx))
  · rintro ⟨j,B,ji,hread,sub⟩
    have ja := historyRel_ordinal.mp ji
    obtain ⟨_,hB⟩ := (historyRead hi).mp hread
    obtain ⟨c,d,rfl,_⟩ := Names.mem_ord.mp ja
    obtain ⟨v,hv⟩ := rankTotal tx
    have oj : OrdCode (ord c d) := ⟨c,d,rfl⟩
    have contra (jv : mem (ord c d) v) : False := by
      obtain ⟨z,w,zx,hw,jw⟩ := (historyRowRanks hv shape).2 _ oj jv
      obtain ⟨q,hq,qj⟩ := (hB.2.2 z).mp
        ((historyRel_row hB.1).mp (sub z zx))
      rw [rankUnique hq hw] at qj
      rcases jw with e | h
      · rw [← e] at qj
        exact Names.irrefl_ord c d qj
      · exact Names.irrefl_ord c d (Names.transOrd h qj)
    apply Arow.mpr
    refine ⟨v,hv,?_⟩
    rcases compare (valueOrd hv) (show OrdCode (ord a b) from ⟨a,b,rfl⟩)
      with e | va | av
    · exact (contra (e.symm ▸ ja)).elim
    · exact va
    · obtain ⟨u,l,rfl⟩ := valueOrd hv
      exact (contra (Names.transOrd av ja)).elim

/-- All entries, not just standard ordinal indices, satisfy the
same guarded recursion on their common history graph. -/
theorem historyAllRules (i k : M) (hi : lt (num 0) i) :
    ∀ a A, G.Reads HistoryRel (historyTag i k) a A →
      ∀ x, Typed x → HistoryShape x →
        (HistoryRel x A ↔ ∃ j B, HistoryRel j a ∧
          G.Reads HistoryRel (historyTag i k) j B ∧
          ∀ z, HistoryRel z x → HistoryRel z B) := by
  intro a A h x tx sh
  obtain ⟨c,d,rfl,_⟩ := Names.mem_ord.mp ((historyRead hi).mp h).1
  exact historyStageRule hi h tx sh

#print axioms historyStageRule
#print axioms historyAllRules
end LTF.TOP1.RankNames
