import LTF.TOP1.RowExt

/-! T1-R: interpret the history constructor as a genuine row in
one extended membership relation. This supplies a literal MapsTo
test for the history, not merely arithmetic codes of its entries.
Shift tags still have no incidence; the full original rank and
reading obligations are not claimed here. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

def HistoryRel (x y : M) :=
  StageMember x y ∨
  ∃ i k, lt (num 0) i ∧ y = historyTag i k ∧ HistoryMember i k x

theorem historyRel_row {x y : M} (sh : RowShape y) :
    HistoryRel x y ↔ StageMember x y := by
  constructor
  · rintro (h | ⟨i,k,_,e,_⟩)
    · exact h
    · rcases sh with ⟨a,b,d⟩ | ⟨s,d⟩ | ⟨a,b,_,d⟩
      · exact (Names.graph_ne_ord (e.symm.trans d)).elim
      · exact (Names.graph_ne_bag (e.symm.trans d)).elim
      · exact (Names.graph_ne_bound (e.symm.trans d)).elim
  · exact Or.inl

theorem historyRel_history {x i k : M} (hi : lt (num 0) i) :
    HistoryRel x (historyTag i k) ↔ HistoryMember i k x := by
  constructor
  · rintro ((⟨a,b,e,_⟩ | ⟨s,e,_⟩ | ⟨a,b,_,e,_⟩) | ⟨a,b,_,e,h⟩)
    · exact (Names.graph_ne_ord e).elim
    · exact (Names.graph_ne_bag e).elim
    · exact (Names.graph_ne_bound e).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj (Names.graph_inj e)
      exact h
  · exact fun h => .inr ⟨i,k,hi,rfl,h⟩

theorem historyRel_ordinal {x i k : M} :
    HistoryRel x (ord i k) ↔ mem x (ord i k) :=
  (historyRel_row (.inl ⟨i,k,rfl⟩)).trans ordinalMember

theorem historyRel_stage {x i k : M} (hi : lt (num 0) i) :
    HistoryRel x (stageTag i k) ↔ Cut (ord i k) x :=
  (historyRel_row (.inr (.inr ⟨i,k,hi,rfl⟩))).trans (infiniteMember hi)

theorem historyDouble {a b p : M} (h : DoubleRow a b p) :
    G.Double HistoryRel a b p :=
  fun z => (historyRel_row h.1).trans (h.2 z)

theorem historyPair {a b p : M} (h : PairRow a b p) :
    G.OP HistoryRel a b p := by
  obtain ⟨u,v,ru,rv,rp⟩ := h
  exact ⟨u,v,historyDouble ru,historyDouble rv,historyDouble rp⟩

/-- Exact reading of the graph, for arbitrary ambient object names. -/
theorem historyRead {i k x y : M} (hi : lt (num 0) i) :
    G.Reads HistoryRel (historyTag i k) x y ↔
      mem x (ord i (S k)) ∧ StageOf x y := by
  constructor
  · rintro ⟨p,hp,op⟩
    obtain ⟨a,b,z,ab,hz,_,pair⟩ := (historyRel_history hi).mp hp
    obtain ⟨rfl,rfl⟩ := G.op_unique op (historyPair pair)
    exact ⟨ab,hz⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp hx
    obtain ⟨p,pair,v⟩ := pairRowRank (ordinalValue a b)
      (stageOfValue hy) (.inl rfl)
    exact ⟨p,(historyRel_history hi).mpr
      ⟨a,b,y,hx,hy,valueDomain v,pair⟩,historyPair pair⟩

/-- The complete history is a literal function graph with the expected
ordinal domain and next stage as codomain. All values are unique. -/
theorem historyMaps (i k : M) (hi : lt (num 0) i) :
    G.MapsTo HistoryRel (historyTag i k) (ord i (S k))
      (stageTag i (S k)) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,b,z,ab,_,_,pair⟩ := (historyRel_history hi).mp hp
    exact ⟨ord a b,z,historyRel_ordinal.mpr ab,historyPair pair⟩
  · intro x hx
    have h := historyRel_ordinal.mp hx
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp h
    obtain ⟨y,hy⟩ := stageOfExists a b
    refine ⟨y,(historyRead hi).mpr ⟨h,hy⟩,?_⟩
    intro z hz
    exact stageOfUnique ((historyRead hi).mp hz).2 hy
  · intro x y h
    obtain ⟨hx,hy⟩ := (historyRead hi).mp h
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp hx
    exact (historyRel_stage hi).mpr ⟨_,stageOfValue hy,hx⟩

def HistoryShape (y : M) :=
  RowShape y ∨ ∃ i k, lt (num 0) i ∧ y = historyTag i k

theorem historyRowRanks {y v : M} (hy : Value Typed Seed y v)
    (sh : HistoryShape y) :
    (∀ x, HistoryRel x y → Cut v x) ∧
    (∀ i, OrdCode i → mem i v → ∃ x w,
      HistoryRel x y ∧ Value Typed Seed x w ∧ LeCode i w) := by
  rcases sh with row | ⟨a,b,ha,rfl⟩
  · obtain ⟨small,cofinal⟩ := rowRanks hy row
    exact ⟨fun x h => small x ((historyRel_row row).mp h),fun i oi h => by
      obtain ⟨x,w,hx,hw,le⟩ := cofinal i oi h
      exact ⟨x,w,.inl hx,hw,le⟩⟩
  · have eq := rankUnique hy (historyValue a b ha)
    subst v
    obtain ⟨small,cofinal⟩ := historyRanks a b
    exact ⟨fun x h => small x ((historyRel_history ha).mp h),fun i oi h => by
      obtain ⟨x,w,hx,hw,le⟩ := cofinal i oi h
      exact ⟨x,w,(historyRel_history ha).mpr hx,hw,le⟩⟩

theorem historyPowerCut {y v : M} (hy : Value Typed Seed y v)
    (shape : HistoryShape y) (i k : M) :
    Cut (ord i (S k)) y ↔ ∀ x, HistoryRel x y → Cut (ord i k) x := by
  obtain ⟨small,cofinal⟩ := historyRowRanks hy shape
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

#print axioms historyRead
#print axioms historyMaps
#print axioms historyRowRanks
#print axioms historyPowerCut
end LTF.TOP1.RankNames
