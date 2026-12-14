import LTF.TOP1.StagePairs

/-! T1-R: membership and exact rank for the candidate history row.
This is the full internal range through the chosen endpoint, with
actual Kuratowski pairs. Uniqueness of the stage and pair names
and transport to the original reading are separate obligations. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

/-- The rank formula for any typed pair, not just the chosen witness. -/
theorem pairRankSame {a b p i k : M}
    (ha : Value Typed Seed a (ord i k))
    (hb : Value Typed Seed b (ord i k))
    (hp : Typed p) (row : PairRow a b p) :
    Value Typed Seed p (ord i (S (S k))) := by
  obtain ⟨u,v,ru,rv,rp⟩ := row
  obtain ⟨q,hq⟩ := rankTotal hp
  have small := (rowRanks hq rp.1).1
  obtain ⟨_,hu,_⟩ := small u ((rp.2 u).mpr (.inl rfl))
  obtain ⟨_,hv,_⟩ := small v ((rp.2 v).mpr (.inr rfl))
  have vu := doubleRank ha ha (.inl rfl) (valueDomain hu) ru
  have vv := doubleRank ha hb (.inl rfl) (valueDomain hv) rv
  exact doubleRank vu vv (.inl rfl) hp rp

def StageOf (i y : M) :=
  RowShape y ∧ Typed y ∧ ∀ x, StageMember x y ↔ Cut i x

theorem stageOfExists (i k : M) : ∃ y, StageOf (ord i k) y := by
  obtain ⟨y,sh,v,h⟩ := stageAt i k
  exact ⟨y,sh,valueDomain v,h⟩

theorem stageOfValue {i k y : M} (h : StageOf (ord i k) y) :
    Value Typed Seed y (ord i k) := by
  obtain ⟨v,hv⟩ := rankTotal h.2.1
  exact exactRowRank hv ⟨i,k,rfl⟩ h.1 h.2.2 ▸ hv

def HistoryMember (i k p : M) :=
  ∃ a b y, mem (ord a b) (ord i (S k)) ∧
    StageOf (ord a b) y ∧ Typed p ∧ PairRow (ord a b) y p

/-- Every index through the endpoint has an actual represented entry. -/
theorem historyEntry {i k a b : M}
    (h : mem (ord a b) (ord i (S k))) :
    ∃ p, HistoryMember i k p ∧
      Value Typed Seed p (ord a (S (S b))) := by
  obtain ⟨y,hy⟩ := stageOfExists a b
  obtain ⟨p,pair,v⟩ := pairRowRank (ordinalValue a b)
    (stageOfValue hy) (.inl rfl)
  exact ⟨p,⟨a,b,y,h,hy,valueDomain v,pair⟩,v⟩

theorem historyEntrySmall {i k p : M} (h : HistoryMember i k p) :
    Cut (ord i (S (S (S k)))) p := by
  obtain ⟨a,b,y,ab,hy,tp,hp⟩ := h
  refine ⟨ord a (S (S b)),
    pairRankSame (ordinalValue a b) (stageOfValue hy) tp hp,?_⟩
  rcases Names.comparable.mp ab with h | ⟨e,h⟩
  · exact Names.comparable.mpr (.inl h)
  · exact Names.comparable.mpr (.inr ⟨e,succ_lt_succ (succ_lt_succ h)⟩)

/-- The endpoint entry itself attains the largest member rank. -/
theorem historyEndpoint (i k : M) :
    ∃ p, HistoryMember i k p ∧
      Value Typed Seed p (ord i (S (S k))) :=
  historyEntry (Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩))

theorem historyValue (i k : M) (hi : lt (num 0) i) :
    Value Typed Seed (historyTag i k) (ord i (S (S (S k)))) := by
  have s : Seed (historyTag i k) (ord i (S (S (S k)))) :=
    .inr (.inr (.inl ⟨i,k,hi,rfl,rfl⟩))
  exact valueSeed recipe (typedSeed s) s

/-- Strictness and cofinality of the full history row, on the same
rank certificate as the existing graph-tag seed. -/
theorem historyRanks (i k : M) :
    (∀ p, HistoryMember i k p → Cut (ord i (S (S (S k)))) p) ∧
    (∀ t, OrdCode t → mem t (ord i (S (S (S k))) ) →
      ∃ p v, HistoryMember i k p ∧ Value Typed Seed p v ∧ LeCode t v) := by
  refine ⟨fun _ => historyEntrySmall,?_⟩
  intro t ht h
  obtain ⟨p,hp,hv⟩ := historyEndpoint i k
  have step : NextCode (ord i (S (S k))) (ord i (S (S (S k)))) :=
    ⟨i,S (S k),rfl,rfl⟩
  exact ⟨p,_,hp,hv,(nextView step ht).mp h⟩

#print axioms pairRankSame
#print axioms stageOfValue
#print axioms historyEntry
#print axioms historyRanks
end LTF.TOP1.RankNames
