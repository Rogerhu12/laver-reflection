import LTF.TOP1.HistoryRows

/-! T1-R: extensional uniqueness on the actual represented stage and
finite pair rows, including all ordinal blocks of a PA model. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem typedNormal {s : M} (h : Typed (bag s)) : Names.normal s := by
  rcases inspect h with ⟨v,seed⟩ | ⟨t,e,n,_⟩
  · exact (seedDisjoint seed s rfl).elim
  · obtain rfl := Names.bag_inj e
    exact n

theorem ordinalRowsExt {i k a b : M}
    (same : ∀ x, StageMember x (ord i k) ↔ StageMember x (ord a b)) :
    ord i k = ord a b := by
  rcases compare (show OrdCode (ord i k) from ⟨i,k,rfl⟩)
    (show OrdCode (ord a b) from ⟨a,b,rfl⟩) with e | h | h
  · exact e
  · exact (Names.irrefl_ord i k
      (ordinalMember.mp ((same _).mpr (ordinalMember.mpr h)))).elim
  · exact (Names.irrefl_ord a b
      (ordinalMember.mp ((same _).mp (ordinalMember.mpr h)))).elim

theorem bagRowsExt {s t : M} (hs : Typed (bag s)) (ht : Typed (bag t))
    (same : ∀ x, StageMember x (bag s) ↔ StageMember x (bag t)) :
    bag s = bag t := by
  have bits (x : M) := bagMember.symm.trans ((same x).trans bagMember)
  rcases lt_trichotomy s t with h | e | h
  · exact ((typedNormal ht).2 s h bits).elim
  · rw [e]
  · exact ((typedNormal hs).2 t h (fun x => (bits x).symm)).elim

theorem ordinalBagRowsNe {i k s : M} (hs : Typed (bag s))
    (same : ∀ x, StageMember x (ord i k) ↔ StageMember x (bag s)) :
    False := by
  exact (typedNormal hs).1 ⟨i,k,fun x =>
    bagMember.symm.trans ((same x).symm.trans (ordinalMember.trans Names.mem_ord))⟩

/-- There is a nonordinal of rank two, even in the smallest block. -/
theorem singletonNonordinal :
    ∃ y : M, Value Typed Seed y (ord (num 0) (S (num 1))) ∧
      ¬ OrdCode y := by
  let a : M := ord (num 0) (num 1)
  have va : Value Typed Seed a a := ordinalValue _ _
  obtain ⟨y,ty,row⟩ := doubleRowExists (valueDomain va) (valueDomain va)
  refine ⟨y,doubleRank va va (.inl rfl) ty row,?_⟩
  rintro ⟨i,k,rfl⟩
  have h : mem a (ord i k) := ordinalMember.mp ((row.2 a).mpr (.inl rfl))
  have z : mem (ord (num 0) (num 0)) a :=
    Names.comparable.mpr (.inr ⟨rfl,zero_lt_one⟩)
  have e := (row.2 (ord (num 0) (num 0))).mp
    (ordinalMember.mpr (Names.transOrd h z))
  rcases e with e | e
  · exact lt_irrefl _ ((Names.ord_inj e).2 ▸ (zero_lt_one (M := M)))
  · exact lt_irrefl _ ((Names.ord_inj e).2 ▸ (zero_lt_one (M := M)))

theorem stageOrdinalRowsNe {i k a b : M} (hi : lt (num 0) i)
    (same : ∀ x, StageMember x (stageTag i k) ↔ StageMember x (ord a b)) :
    False := by
  obtain ⟨y,vy,ny⟩ := singletonNonordinal (M := M)
  have cut : Cut (ord i k) y := ⟨_,vy,Names.comparable.mpr (.inl hi)⟩
  have ym := ordinalMember.mp ((same y).mp ((infiniteMember hi).mpr cut))
  obtain ⟨j,l,e,_⟩ := Names.mem_ord.mp ym
  exact ny ⟨j,l,e⟩

theorem stageBagRowsNe {i k s : M} (hi : lt (num 0) i)
    (same : ∀ x, StageMember x (stageTag i k) ↔ StageMember x (bag s)) :
    False := by
  have bound (z : M) (hz : Names.predOf z i k) : lt z s := by
    have mz : mem z (ord i k) := Names.mem_ord.mpr hz
    have c : Cut (ord i k) z := ⟨z,ordinalMemberRanks mz,mz⟩
    exact Names.bit_lt (bagMember.mp ((same z).mp ((infiniteMember hi).mpr c)))
  have iz := Names.bounded_pred bound
  exact lt_irrefl _ (iz ▸ hi)

theorem stageRowsExt {i k a b : M}
    (hi : lt (num 0) i) (ha : lt (num 0) a)
    (same : ∀ x, StageMember x (stageTag i k) ↔ StageMember x (stageTag a b)) :
    stageTag i k = stageTag a b := by
  have e := exactRowRank (infiniteStageRow i k hi).2.1
    (show OrdCode (ord a b) from ⟨a,b,rfl⟩)
    (.inr (.inr ⟨i,k,hi,rfl⟩))
    (fun x => (same x).trans (infiniteMember ha))
  obtain ⟨rfl,rfl⟩ := Names.ord_inj e
  rfl

theorem rowExt {x y : M} (tx : Typed x) (ty : Typed y)
    (rx : RowShape x) (ry : RowShape y)
    (same : ∀ z, StageMember z x ↔ StageMember z y) : x = y := by
  rcases rx with ⟨i,k,rfl⟩ | ⟨s,rfl⟩ | ⟨i,k,hi,rfl⟩
  · rcases ry with ⟨a,b,rfl⟩ | ⟨t,rfl⟩ | ⟨a,b,ha,rfl⟩
    · exact ordinalRowsExt same
    · exact (ordinalBagRowsNe ty same).elim
    · exact (stageOrdinalRowsNe ha (fun z => (same z).symm)).elim
  · rcases ry with ⟨a,b,rfl⟩ | ⟨t,rfl⟩ | ⟨a,b,ha,rfl⟩
    · exact (ordinalBagRowsNe tx (fun z => (same z).symm)).elim
    · exact bagRowsExt tx ty same
    · exact (stageBagRowsNe ha (fun z => (same z).symm)).elim
  · rcases ry with ⟨a,b,rfl⟩ | ⟨t,rfl⟩ | ⟨a,b,ha,rfl⟩
    · exact (stageOrdinalRowsNe hi same).elim
    · exact (stageBagRowsNe hi same).elim
    · exact stageRowsExt hi ha same

theorem stageOfUnique {i x y : M} (hx : StageOf i x) (hy : StageOf i y) :
    x = y := rowExt hx.2.1 hy.2.1 hx.1 hy.1
      (fun z => (hx.2.2 z).trans (hy.2.2 z).symm)

theorem doubleRowUnique {a b x y : M} (tx : Typed x) (ty : Typed y)
    (hx : DoubleRow a b x) (hy : DoubleRow a b y) : x = y :=
  rowExt tx ty hx.1 hy.1 (fun z => (hx.2 z).trans (hy.2 z).symm)

theorem pairPartsTyped {a b p : M} (hp : Typed p) (h : DoubleRow a b p) :
    Typed a ∧ Typed b := by
  obtain ⟨v,hv⟩ := rankTotal hp
  have small := (rowRanks hv h.1).1
  exact ⟨cutTyped (small a ((h.2 a).mpr (.inl rfl))),
    cutTyped (small b ((h.2 b).mpr (.inr rfl)))⟩

theorem pairRowUnique {a b p q : M} (tp : Typed p) (tq : Typed q)
    (hp : PairRow a b p) (hq : PairRow a b q) : p = q := by
  obtain ⟨u,v,ru,rv,rp⟩ := hp
  obtain ⟨s,t,rs,rt,rq⟩ := hq
  obtain ⟨tu,tv⟩ := pairPartsTyped tp rp
  obtain ⟨ts,tt⟩ := pairPartsTyped tq rq
  obtain rfl := doubleRowUnique tu ts ru rs
  obtain rfl := doubleRowUnique tv tt rv rt
  exact doubleRowUnique tp tq rp rq

/-- The chosen history index determines exactly one stage and one
pair entry on the enlarged carrier. -/
theorem historyEntryUnique {a b y z p q : M}
    (hy : StageOf (ord a b) y) (hz : StageOf (ord a b) z)
    (tp : Typed p) (tq : Typed q)
    (hp : PairRow (ord a b) y p) (hq : PairRow (ord a b) z q) : p = q := by
  obtain rfl := stageOfUnique hy hz
  exact pairRowUnique tp tq hp hq

#print axioms rowExt
#print axioms stageOfUnique
#print axioms pairRowUnique
#print axioms historyEntryUnique
end LTF.TOP1.RankNames
