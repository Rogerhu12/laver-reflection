import LTF.TOP1.HistoryRelation
import LTF.G.Ranks

/-! T1-R: an obstruction to retaining the old fixed block shift
after genuine rank rows are installed. The distinguishing test
uses only membership and equality, with all quantifiers bounded
by ordinal rows. This is not an obstruction to the Challenge. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

theorem historyOrdinalClosed (i k : M) :
    G.Closed HistoryRel (ord i k) := by
  intro x hx y hy
  have xm := historyRel_ordinal.mp hx
  obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp xm
  exact historyRel_ordinal.mpr (Names.transOrd xm (historyRel_ordinal.mp hy))

theorem historyOrdinal (i k : M) :
    G.Ordinal HistoryRel (ord i k) := by
  refine ⟨historyOrdinalClosed i k,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp hx)
    exact historyOrdinalClosed a b
  · intro x y hx hy
    obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp hx)
    obtain ⟨c,d,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp hy)
    rcases Names.lex a b c d with e | e | e
    · exact .inl e
    · exact .inr (.inl (historyRel_ordinal.mpr e))
    · exact .inr (.inr (historyRel_ordinal.mpr e))

theorem historyLimitIff (i k : M) :
    G.Limit HistoryRel (ord i k) ↔ lt (num 0) i ∧ k = num 0 := by
  constructor
  · intro h
    rcases zero_or_succ k with rfl | ⟨j,rfl⟩
    · rcases zero_or_succ i with rfl | ⟨a,rfl⟩
      · exact (h.2.1 (fun x hx => Names.zeroEmpty x (historyRel_ordinal.mp hx))).elim
      · exact ⟨zero_lt_succ _,rfl⟩
    · have m : HistoryRel (ord i j) (ord i (S j)) :=
        historyRel_ordinal.mpr (Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩))
      obtain ⟨z,hz,sz⟩ := h.2.2 _ m
      have mz := historyRel_ordinal.mp hz
      obtain ⟨a,b,rfl,_⟩ := Names.mem_ord.mp mz
      have sm := historyRel_ordinal.mp sz
      have next : NextCode (ord i j) (ord i (S j)) := ⟨i,j,rfl,rfl⟩
      rcases (nextView next (show OrdCode (ord a b) from ⟨a,b,rfl⟩)).mp mz with e | h
      · rw [e] at sm
        exact (Names.irrefl_ord i j sm).elim
      · exact (Names.irrefl_ord i j (Names.transOrd h sm)).elim
  · rintro ⟨hi,rfl⟩
    refine ⟨historyOrdinal i (num 0),?_,?_⟩
    · intro h
      exact h (ord (num 0) (num 0))
        (historyRel_ordinal.mpr (Names.comparable.mpr (.inl hi)))
    · intro x hx
      obtain ⟨a,b,rfl,small⟩ := Names.mem_ord.mp (historyRel_ordinal.mp hx)
      have ai : lt a i := small.resolve_right (fun e => not_lt_zero _ e.2)
      exact ⟨ord a (S b),
        historyRel_ordinal.mpr (Names.comparable.mpr (.inl ai)),
        historyRel_ordinal.mpr (Names.comparable.mpr (.inr ⟨rfl,lt_succ_self _⟩))⟩

/-- Exactly one nonzero limit ordinal lies below x. -/
def OneLimitBelow (x : M) :=
  ∃ u, HistoryRel u x ∧ G.Limit HistoryRel u ∧
    ∀ v, HistoryRel v x → G.Limit HistoryRel v → v = u

private theorem oneTwo : lt (num 1 : M) (num 2) := by
  rw [numeral 1]
  exact lt_succ_self _

theorem oneLimitAtTwo : OneLimitBelow (ord (num 2) (num 0) : M) := by
  refine ⟨ord (num 1) (num 0),
    historyRel_ordinal.mpr (Names.comparable.mpr (.inl oneTwo)),
    (historyLimitIff _ _).mpr ⟨zero_lt_one,rfl⟩,?_⟩
  intro v hv hl
  obtain ⟨a,b,rfl,small⟩ := Names.mem_ord.mp (historyRel_ordinal.mp hv)
  obtain ⟨apos,rfl⟩ := (historyLimitIff _ _).mp hl
  have a2 : lt a (num 2) := small.resolve_right (fun e => not_lt_zero _ e.2)
  have eq : a = num 1 := by
    rw [numeral 1] at a2
    rcases lt_succ.mp a2 with h | h
    · rw [numeral 0] at h
      rcases lt_succ.mp h with h | h
      · exact (not_lt_zero _ h).elim
      · exact (lt_irrefl _ (h ▸ apos)).elim
    · exact h
  rw [eq]

theorem notOneLimitAtThree :
    ¬ OneLimitBelow (ord (S (num 2)) (num 0) : M) := by
  rintro ⟨u,_,_,uniq⟩
  have e1 := uniq (ord (num 1) (num 0))
    (historyRel_ordinal.mpr (Names.comparable.mpr
      (.inl (lt_trans oneTwo (lt_succ_self _)))))
    ((historyLimitIff _ _).mpr ⟨zero_lt_one,rfl⟩)
  have e2 := uniq (ord (num 2) (num 0))
    (historyRel_ordinal.mpr (Names.comparable.mpr (.inl (lt_succ_self _))))
    ((historyLimitIff _ _).mpr ⟨zero_lt_two,rfl⟩)
  have e := (Names.ord_inj (e1.trans e2.symm)).1
  exact lt_irrefl _ (e ▸ (oneTwo (M := M)))

/-- The original move of ordinal block two to block three cannot
preserve this single bounded membership-language test. -/
theorem fixedBlockShiftFails :
    OneLimitBelow (ord (num 2) (num 0) : M) ∧
      ¬ OneLimitBelow (ord (S (num 2)) (num 0) : M) :=
  ⟨oneLimitAtTwo,notOneLimitAtThree⟩

#print axioms historyLimitIff
#print axioms fixedBlockShiftFails
end LTF.TOP1.RankNames
