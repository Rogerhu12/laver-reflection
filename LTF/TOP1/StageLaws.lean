import LTF.TOP1.StageRows

/-! T1-R: rank calibration of all stage objects and the actual
successor and limit cut laws on the non-graph part of the candidate
carrier. The missing graph incidence is not silently treated as an
empty set in these statements. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

def RowShape (y : M) :=
  (∃ i k, y = ord i k) ∨ (∃ s, y = bag s) ∨
  ∃ i k, lt (num 0) i ∧ y = stageTag i k

theorem stageMemberDef : Definable₂ (StageMember (M := M)) := by
  have md := FiniteGraph.memDef (M := M)
  have rd := rankDef (M := M)
  unfold StageMember Cut stageTag Names.ord Names.bag Names.boundary bit pair S
  definable

theorem stageAt (i k : M) :
    ∃ y, RowShape y ∧ Value Typed Seed y (ord i k) ∧
      ∀ x, StageMember x y ↔ Cut (ord i k) x := by
  rcases lt_trichotomy (num 0 : M) i with hi | e | hi
  · obtain ⟨_,v,row⟩ := infiniteStageRow i k hi
    exact ⟨stageTag i k,.inr (.inr ⟨i,k,hi,rfl⟩),v,row⟩
  · subst i
    obtain ⟨b,hb⟩ := finiteCutBound k
    obtain ⟨y,h⟩ := boundedRow (cutDef (ord (num 0) k)) b hb
      (fun _ h => cutTyped h)
    have make (y : M) (s : RowShape y) (t : Typed y)
        (row : ∀ x, StageMember x y ↔ Cut (ord (num 0) k) x) :
        Value Typed Seed y (ord (num 0) k) := by
      obtain ⟨v,hv⟩ := rankTotal t
      have e := exactRowRank hv ⟨num 0,k,rfl⟩ s row
      exact e ▸ hv
    rcases h with ⟨ty,j,rfl,h⟩ | ⟨ty,s,rfl,h⟩
    · let sh : RowShape (ord (num 0) j) := .inl ⟨_,_,rfl⟩
      have row (x : M) := ordinalMember.trans (h x)
      exact ⟨_,sh,make _ sh ty row,row⟩
    · let sh : RowShape (bag s) := .inr (.inl ⟨s,rfl⟩)
      have row (x : M) := bagMember.trans (h x)
      exact ⟨_,sh,make _ sh ty row,row⟩
  · exact (not_lt_zero _ hi).elim

/-- Full member quantifier for each of the realized row types.
The graph cases will need their own strict/cofinal theorem. -/
theorem powerCut {y v : M} (hy : Value Typed Seed y v)
    (shape : RowShape y) (i k : M) :
    Cut (ord i (S k)) y ↔ ∀ x, StageMember x y → Cut (ord i k) x := by
  obtain ⟨small,cofinal⟩ := rowRanks hy shape
  have ni : NextCode (ord i k) (ord i (S k)) := ⟨i,k,rfl,rfl⟩
  constructor
  · rintro ⟨w,hw,h⟩ x hx
    have e := rankUnique hw hy
    rw [e] at h
    obtain ⟨q,hq,qv⟩ := small x hx
    refine ⟨q,hq,?_⟩
    rcases (nextView ni (valueOrd hy)).mp h with e | vi
    · exact e ▸ qv
    · exact Names.transOrd vi qv
  · intro all
    refine ⟨v,hy,?_⟩
    rcases compare (valueOrd hy) (show OrdCode (ord i k) from ⟨i,k,rfl⟩)
      with e | vi | iv
    · exact (nextView ni (valueOrd hy)).mpr (.inl e)
    · exact (nextView ni (valueOrd hy)).mpr (.inr vi)
    · obtain ⟨x,w,hx,hw,le⟩ := cofinal (ord i k) ⟨i,k,rfl⟩ iv
      obtain ⟨q,hq,qi⟩ := all x hx
      rw [rankUnique hq hw] at qi
      rcases le with e | iw
      · rw [← e] at qi
        exact (Names.irrefl_ord i k qi).elim
      · exact (Names.irrefl_ord i k (Names.transOrd qi iw)).elim

/-- At each block boundary the full rank cut is the union of the
earlier cuts. The witnesses retain the same computed rank. -/
theorem limitCut (i x : M) :
    Cut (ord i (num 0)) x ↔
      ∃ a b, lt a i ∧ Cut (ord a b) x := by
  constructor
  · rintro ⟨v,hv,vi⟩
    obtain ⟨a,b,rfl⟩ := valueOrd hv
    have ai : lt a i := by
      rcases Names.comparable.mp vi with ai | ⟨_,h⟩
      · exact ai
      · exact (not_lt_zero _ h).elim
    exact ⟨a,S b,ai,ord a b,hv,
      Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩)⟩
  · rintro ⟨a,b,ai,v,hv,va⟩
    exact ⟨v,hv,Names.transOrd (Names.comparable.mpr (.inl ai)) va⟩

#print axioms stageMemberDef
#print axioms stageAt
#print axioms powerCut
#print axioms limitCut
end LTF.TOP1.RankNames
