import LTF.TOP1.LimitShiftTest
import LTF.TOP1.HistoryDef

/-! T1-R: the next-limit operation on the represented ordinal blocks
is internally definable. A PA-definable embedding of an initial block
segment preserving this bounded membership test fixes every block,
including nonstandard indices. This is a restriction on the candidate
ordinal carrier, not on the independent Challenge. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

def NextLimitBlock (x y : M) :=
  HistoryRel x y ∧ G.Limit HistoryRel y ∧
    ∀ z, HistoryRel x z → HistoryRel z y → ¬ G.Limit HistoryRel z

theorem blockBefore {a b : M} :
    HistoryRel (ord a (num 0)) (ord b (num 0)) ↔ lt a b := by
  constructor
  · intro h
    exact (Names.comparable.mp (historyRel_ordinal.mp h)).resolve_right
      (fun e => not_lt_zero _ e.2)
  · intro h
    exact historyRel_ordinal.mpr (Names.comparable.mpr (.inl h))

theorem nextLimitBlockIff (a b : M) :
    NextLimitBlock (ord a (num 0)) (ord b (num 0)) ↔ b = S a := by
  constructor
  · rintro ⟨ab,_,none⟩
    have h := blockBefore.mp ab
    rcases lt_trichotomy b (S a) with small | eq | large
    · rcases lt_succ.mp small with ba | ba
      · exact (lt_irrefl _ (lt_trans h ba)).elim
      · exact (lt_irrefl _ (ba ▸ h)).elim
    · exact eq
    · exact (none (ord (S a) (num 0))
        (blockBefore.mpr (lt_succ_self _)) (blockBefore.mpr large)
        ((historyLimitIff _ _).mpr ⟨zero_lt_succ _,rfl⟩)).elim
  · rintro rfl
    refine ⟨blockBefore.mpr (lt_succ_self _),
      (historyLimitIff _ _).mpr ⟨zero_lt_succ _,rfl⟩,?_⟩
    intro z az zb lim
    obtain ⟨c,d,rfl,_⟩ := Names.mem_ord.mp (historyRel_ordinal.mp zb)
    obtain ⟨_,rfl⟩ := (historyLimitIff _ _).mp lim
    have ac := blockBefore.mp az
    rcases lt_succ.mp (blockBefore.mp zb) with ca | ca
    · exact lt_irrefl _ (lt_trans ac ca)
    · exact lt_irrefl _ (ca ▸ ac)

/-- This induction is internal to the PA model, not induction over
the external standard numerals. The preservation hypothesis is one
bounded membership-language test, not full elementarity. -/
theorem noDefinableLimitShift (F : M → M → Prop) (df : Definable₂ F)
    (H : M)
    (base : F (num 0) (num 0))
    (total : ∀ i, lt i H → ∃ j, F i j)
    (unique : ∀ i j k, F i j → F i k → j = k)
    (preserve : ∀ i j k l, F i k → F j l →
      NextLimitBlock (ord i (num 0)) (ord j (num 0)) →
      NextLimitBlock (ord k (num 0)) (ord l (num 0))) :
    ∀ i j, lt i H → F i j → j = i := by
  have dd : Definable (fun i => lt i H → F i i) := by definable
  have fixed (i : M) : lt i H → F i i := by
    apply induction_on i dd
    · exact fun _ => base
    · intro n ih hn
      have fn := ih (lt_trans (lt_succ_self _) hn)
      obtain ⟨j,hj⟩ := total (S n) hn
      have eq := (nextLimitBlockIff n j).mp
        (preserve n (S n) n j fn hj ((nextLimitBlockIff _ _).mpr rfl))
      exact eq ▸ hj
  intro i j hi hj
  exact unique i j i hj (fixed i hi)

#print axioms nextLimitBlockIff
#print axioms noDefinableLimitShift
end LTF.TOP1.RankNames
