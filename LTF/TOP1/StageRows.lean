import LTF.TOP1.FiniteCut

/-! T1-R: actual member rows of rank stages, without postulating any
graph incidence. The enlarged carrier is still a candidate; no
identification with the old H6 truth reading is asserted. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

/-- Member rows for ordinal, finite bag and infinite stage tags.
Graph tags deliberately have no row in this relation yet. -/
def StageMember (x y : M) :=
  (∃ i k, y = ord i k ∧ mem x y) ∨
  (∃ s, y = bag s ∧ bit s x) ∨
  ∃ i k, lt (num 0) i ∧ y = stageTag i k ∧ Cut (ord i k) x

theorem ordinalValue (i k : M) :
    Value Typed Seed (ord i k) (ord i k) := by
  have s : Seed (ord i k) (ord i k) := .inl ⟨i,k,rfl,rfl⟩
  exact valueSeed recipe (typedSeed s) s

theorem ordinalMember {x i k : M} :
    StageMember x (ord i k) ↔ mem x (ord i k) := by
  constructor
  · rintro (⟨_,_,_,h⟩ | ⟨_,e,_⟩ | ⟨_,_,_,e,_⟩)
    · exact h
    · exact (Names.bag_ne_ord e.symm).elim
    · exact (Names.bound_ne_ord e.symm).elim
  · exact fun h => .inl ⟨i,k,rfl,h⟩

theorem bagMember {x s : M} :
    StageMember x (bag s) ↔ bit s x := by
  constructor
  · rintro (⟨_,_,e,_⟩ | ⟨t,e,h⟩ | ⟨_,_,_,e,_⟩)
    · exact (Names.bag_ne_ord e).elim
    · obtain rfl := Names.bag_inj e
      exact h
    · exact (Names.bound_ne_bag e.symm).elim
  · exact fun h => .inr (.inl ⟨s,rfl,h⟩)

theorem infiniteMember {x i k : M} (hi : lt (num 0) i) :
    StageMember x (stageTag i k) ↔ Cut (ord i k) x := by
  constructor
  · rintro (⟨_,_,e,_⟩ | ⟨_,e,_⟩ | ⟨j,l,_,e,h⟩)
    · exact (Names.bound_ne_ord e).elim
    · exact (Names.bound_ne_bag e).elim
    · obtain ⟨rfl,rfl⟩ := pair_inj (Names.boundary_inj e)
      exact h
  · exact fun h => .inr (.inr ⟨i,k,hi,rfl,h⟩)

theorem finiteStageRow (k : M) :
    ∃ y, Typed y ∧ (∀ x, StageMember x y ↔ Cut (ord (num 0) k) x) := by
  obtain ⟨b,hb⟩ := finiteCutBound k
  obtain ⟨y,h⟩ := boundedRow (cutDef (ord (num 0) k)) b hb
    (fun _ h => cutTyped h)
  rcases h with ⟨ty,j,rfl,h⟩ | ⟨ty,s,rfl,h⟩
  · exact ⟨ord (num 0) j,ty,fun x => ordinalMember.trans (h x)⟩
  · exact ⟨bag s,ty,fun x => bagMember.trans (h x)⟩

theorem infiniteStageRow (i k : M) (hi : lt (num 0) i) :
    Typed (stageTag i k) ∧
    Value Typed Seed (stageTag i k) (ord i k) ∧
    (∀ x, StageMember x (stageTag i k) ↔ Cut (ord i k) x) := by
  have s : Seed (stageTag i k) (ord i k) := .inr (.inl ⟨i,k,hi,rfl,rfl⟩)
  exact ⟨typedSeed s,valueSeed recipe (typedSeed s) s,
    fun _ => infiniteMember hi⟩

/-- An ordinal member's certificate is independent of the containing
row: the same ordinal name is its own rank. -/
theorem ordinalMemberRanks {x i k : M} (h : mem x (ord i k)) :
    Value Typed Seed x x := by
  obtain ⟨j,l,rfl,_⟩ := Names.mem_ord.mp h
  exact ordinalValue j l

/-- Every represented non-graph row has the exact strict/cofinal
rank property, including the genuinely unbounded stage rows. -/
theorem rowRanks {y v : M} (hy : Value Typed Seed y v)
    (shape : (∃ i k, y = ord i k) ∨ (∃ s, y = bag s) ∨
      ∃ i k, lt (num 0) i ∧ y = stageTag i k) :
    (∀ x, StageMember x y → Cut v x) ∧
    (∀ i, OrdCode i → mem i v → ∃ x w,
      StageMember x y ∧ Value Typed Seed x w ∧ LeCode i w) := by
  rcases shape with ⟨a,b,rfl⟩ | ⟨s,rfl⟩ | ⟨a,b,ha,rfl⟩
  · have e := rankUnique hy (ordinalValue a b)
    subst v
    exact ⟨fun x h => ⟨x,ordinalMemberRanks (ordinalMember.mp h),
      ordinalMember.mp h⟩,fun i _ h => ⟨i,i,ordinalMember.mpr h,
      ordinalMemberRanks h,.inl rfl⟩⟩
  · obtain ⟨small,cofinal⟩ := valueBag recipe hy
    exact ⟨fun x h => small x (bagMember.mp h),fun i oi h => by
      obtain ⟨x,w,hx,hw,le⟩ := cofinal i oi h
      exact ⟨x,w,bagMember.mpr hx,hw,le⟩⟩
  · have e := rankUnique hy (infiniteStageRow a b ha).2.1
    subst v
    refine ⟨fun _ h => (infiniteMember ha).mp h,?_⟩
    intro i oi h
    obtain ⟨c,d,rfl⟩ := oi
    have hv := ordinalValue c d
    exact ⟨ord c d,ord c d,(infiniteMember ha).mpr ⟨_,hv,h⟩,hv,.inl rfl⟩

/-- Equality of a row with a rank cut forces its computed rank.
Both directions use actual membership, not a numerical upper bound. -/
theorem exactRowRank {y v i : M}
    (hy : Value Typed Seed y v) (oi : OrdCode i)
    (shape : (∃ a b, y = ord a b) ∨ (∃ s, y = bag s) ∨
      ∃ a b, lt (num 0) a ∧ y = stageTag a b)
    (row : ∀ x, StageMember x y ↔ Cut i x) : v = i := by
  obtain ⟨small,cofinal⟩ := rowRanks hy shape
  rcases compare (valueOrd hy) oi with e | vi | iv
  · exact e
  · obtain ⟨a,b,ev⟩ := valueOrd hy
    have self : Value Typed Seed v v := ev.symm ▸ ordinalValue a b
    obtain ⟨w,hw,wv⟩ := small v ((row v).mpr ⟨v,self,vi⟩)
    have eq := rankUnique hw self
    rw [eq,ev] at wv
    exact (Names.irrefl_ord a b wv).elim
  · obtain ⟨x,w,hx,hw,le⟩ := cofinal i oi iv
    obtain ⟨q,hq,qi⟩ := (row x).mp hx
    have eq := rankUnique hq hw
    rw [eq] at qi
    obtain ⟨a,b,rfl⟩ := oi
    rcases le with e | iw
    · rw [← e] at qi
      exact (Names.irrefl_ord a b qi).elim
    · exact (Names.irrefl_ord a b (Names.transOrd qi iw)).elim

#print axioms finiteStageRow
#print axioms infiniteStageRow
#print axioms rowRanks
#print axioms exactRowRank
end LTF.TOP1.RankNames
