import LTF.RULES.RankTailRefutationData
import LTF.RULES.RankTailTruncatedJoint

/-! A blocked improvement really produces an unsatisfiable finite
assignment problem. The catalogue and output cutoff are fixed before
the later Mask; its exact slices remain the actual source assertions.
No failed constraint or table-existence input is assumed. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open ResponsePrefixes (Valued Visible Raises)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k columns levels q chosen old : M}
variable {cut rows z boundary p s u v actualChallenge fresh : M}

theorem universalBit {key : M} (universal : Truncate.Universal key) :
    Coded.Terminal z key ↔ bit z key := by
  constructor
  · rintro (atomic | ⟨_,yes⟩)
    · exact (Coded.atomicNotUniversal atomic universal).elim
    · exact yes
  · exact fun yes => .inr ⟨universal,yes⟩

/-- Only the admitted environments used by the real table are
required. The original finite catalogue still records all raw clauses. -/
theorem Checked.lowAt
    (catalog : FiniteCut.Catalogue cut rows) (checked : Checked h rows z) :
    Truncate.LowAt (Coded.Terminal z) h boundary cut := by
  intro c e typed point
  have room : le (S c) cut :=
    succ_le_of_lt (lt_trans (fst_lt_pair c e) point)
  have envSmall : lt e cut := lt_trans (snd_lt_pair c e) point
  refine ⟨?_,?_,?_⟩
  · intro x y a d degree small formed safe sub _ _
    have headSmall : lt (atom 4 x a) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.leftSmall 3 (atom 4 x a) d) small) room
    have tailSmall : lt d cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.rightSmall 3 (atom 4 x a) d) small) room
    have hit := (catalog (atom 4 x a) d e).mpr
      ⟨headSmall,tailSmall,envSmall,.inl ⟨x,y,a,rfl,formed,safe,sub⟩⟩
    exact (Patch.implication (Coded.terminalDefined z) (atom 4 x a) d e).mpr
      (checked _ _ _ hit typed)
  · intro i a b degree wa wb absent small _ _
    have headSmall : lt (atom 4 i (atom 3 a b)) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.leftSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b))) small) room
    have tailSmall : lt (atom 3 a (atom 4 i b)) cut :=
      lt_of_lt_of_le
        (lt_trans (Choice.rightSmall 3 (atom 4 i (atom 3 a b))
          (atom 3 a (atom 4 i b))) small) room
    have hit := (catalog (atom 4 i (atom 3 a b))
        (atom 3 a (atom 4 i b)) e).mpr
      ⟨headSmall,tailSmall,envSmall,
        .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,absent⟩)⟩
    exact (Patch.implication (Coded.terminalDefined z)
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
      (checked _ _ _ hit typed)
  · intro i a degree formed small _ _ yes
    have headSmall : lt (atom 4 i a) cut := lt_of_lt_of_le small room
    have tailSmall : lt a cut := lt_trans (Choice.rightSmall 4 i a) headSmall
    have hit := (catalog (atom 4 i a) a e).mpr
      ⟨headSmall,tailSmall,envSmall,.inr (.inr ⟨i,a,rfl,rfl,formed⟩)⟩
    exact checked _ _ _ hit typed yes

/-- Exact finite observations of the reconstructed table, including
the unchanged lower rows and every old true bit at the chosen degree. -/
theorem RaiseBits.realizes
    (bits : RaiseBits h k columns q chosen old z)
    (atDegree : Coded.UniversalAt q chosen)
    (visible : Visible h k chosen) (below : lt q boundary)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark fresh c e ↔ Truncate.Read
        (Truncate.Terminal (Coded.Terminal z) boundary) c e)) :
    Raises h k columns q chosen old fresh := by
  have observation {degree key : M}
      (ranked : Coded.UniversalAt degree key) (inside : lt degree boundary) :
      Valued h k fresh key ↔ Visible h k key ∧ bit z key :=
    (ResponsePrefixes.valuedReading
      (Truncate.terminalDefined (Coded.terminalDefined z) boundary)
      ranked.1 matching).trans
      (and_congr Iff.rfl
        ((ResponsePrefixes.truncatedObservation ranked inside).trans
          (universalBit ranked.1)))
  refine ⟨?_,?_,?_⟩
  · intro a b lower bounded ranked
    exact (bits.1 a b lower bounded ranked).trans
      (observation ranked (lt_trans lower below)).symm
  · intro b bounded ranked yes
    exact (observation ranked below).mpr
      ⟨valuedVisible yes,bits.2.1 b bounded ranked yes⟩
  · exact (observation atDegree below).mpr ⟨visible,bits.2.2⟩

/-- A satisfying assignment constructs a genuine atomic response
for the same seed and an actual improvement of the old observations. -/
theorem Good.realizes
    (good : Good h u v rows cut k columns q chosen old z)
    (catalog : FiniteCut.Catalogue cut rows)
    (source : Mask h actualChallenge p s)
    (enough : le cut actualChallenge)
    (keep : Free.Includes seedP seedS p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (bigger : le r boundary) (prefixRoom : le k cut)
    (atDegree : Coded.UniversalAt q chosen)
    (visible : Visible h k chosen) (below : lt q boundary) :
    ∃ fresh, AtomicResponses.Family h r seedP seedS cut fresh ∧
      Raises h k columns q chosen old fresh := by
  obtain ⟨fresh,family,matching,_⟩ :=
    Truncate.atomicFamilyFromLow source enough keep left right bigger
      (Checked.lowAt catalog good.2.1) good.1
  refine ⟨fresh,family,good.2.2.realizes atDegree visible below ?_⟩
  intro c e _ _ small
  exact matching c e (lt_of_lt_of_le small prefixRoom)

/-- The obstruction bound precedes the output catalogue and every
later actual Mask. Unsatisfiability includes all three priority
constraints; it is not merely failure of the source signs. -/
theorem blocked
    (best : ResponsePrefixes.Best h r seedP seedS k columns levels old)
    (lower : lt q levels) (small : lt chosen columns)
    (atDegree : Coded.UniversalAt q chosen)
    (denied : ¬ Valued h k old chosen)
    (visible : Visible h k chosen)
    (bigger : le r boundary) (below : lt q boundary) :
    ∃ bound, ∀ cut, le bound cut →
      ∀ rows, FiniteCut.Catalogue cut rows →
      ∀ actualChallenge p s u v,
        Mask h actualChallenge p s → le cut actualChallenge →
        Free.Includes seedP seedS p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        ∀ z, ¬ Good h u v rows cut k columns q chosen old z := by
  obtain ⟨bound,blocked⟩ := best.blockRaise lower small atDegree denied
  refine ⟨add bound k,?_⟩
  intro cut later rows catalog challenge p s u v source enough keep left right z good
  have after : le bound cut := le_trans (le_add_right bound k) later
  have prefixRoom : le k cut := le_trans (le_add_left bound k) later
  obtain ⟨fresh,family,improved⟩ :=
    good.realizes catalog source enough keep left right bigger prefixRoom
      atDegree visible below
  exact blocked cut after fresh family improved

#print axioms Checked.lowAt
#print axioms RaiseBits.realizes
#print axioms Good.realizes
#print axioms blocked
end LTF.RULES.RankTail.FiniteRefutation
