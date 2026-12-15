import LTF.RULES.RankTailTable
import LTF.RULES.RankTailAtomic
import LTF.RULES.RankTailAtomicLive
import LTF.RULES.MultiArchiveTable

/-! Actual joint completions for original persistent WF supports and
for the atomic base of the new strict-tail masks. One archive is chosen
before all assignments, then every local table is a projection of its
single source-pair table. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h archive cut t e c p s b u v : M}

theorem archiveLocal
    (table : MultiArchiveTable.Table h archive cut t)
    (best : MultiArchiveMax.Maximal h cut archive)
    (live : Stable.Live (names h) (chart selector) p s)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) : LocalTable p s e (S c) t := by
  have defined : Definable (fun d : M => mark t d e) := by
    unfold Definable
    exact dp_mark (dt_const t) (dt_var 0) (dt_const e)
  obtain ⟨value,put,get⟩ := B.HeadCheck.table defined (S c)
  have matching (d : M) (low : lt d (S c)) : bit value d ↔ mark t d e :=
    ⟨get d,put d low⟩
  have bounded (d : M) (low : lt d (S c)) : lt (pair d e) cut :=
    MultiArchiveMax.pointSmall (lt_succ.mp low) small
  have laws : Free.Laws (S c) value := by
    intro d low a
    constructor
    · intro equal
      subst d
      have child := lt_trans (Choice.negSmall a) low
      exact (matching _ low).trans
        ((table.negative (bounded _ low)).trans (not_congr (matching a child).symm))
    · intro b equal
      subst d
      have left := lt_trans (Choice.leftSmall 3 a b) low
      have right := lt_trans (Choice.rightSmall 3 a b) low
      exact (matching _ low).trans
        ((table.implication (bounded _ low)).trans
          (imp_congr (matching a left).symm (matching b right).symm))
  have assertions : ∀ d, lt d (S c) → Free.Asserts p s d e (bit value d) := by
    intro d low
    constructor
    · intro hit
      exact (matching d low).mpr
        ((table.support best live (formed d e (.inl hit)) admitted (bounded d low)).1 hit)
    · intro hit yes
      exact (table.support best live (formed d e (.inr hit)) admitted
        (bounded d low)).2 hit ((matching d low).mp yes)
  have raw (o d : M) (checked : LA2.Checker.Cases o d) (low : lt d (S c)) :
      bit value d :=
    (matching d low).mpr (table.logical best admitted checked (bounded d low))
  refine ⟨value,⟨⟨laws,assertions⟩,?_,?_,?_,?_,?_⟩,matching⟩
  · intro x y a d low wf safe run
    exact raw _ _ (LA2.Checker.Cases.inst x y a d wf safe run) low
  · intro x a b wa wb absent low
    exact raw _ _ (LA2.Checker.Cases.dist x a b wa wb absent) low
  · intro x y a d low wf safe run
    exact raw _ _ (LA2.Checker.Cases.repl x y a d wf safe run) low
  · intro x a wf low yes
    have child := lt_trans (Choice.rightSmall 4 x a) low
    exact (matching a child).mpr
      (table.self best admitted wf (bounded _ low) ((matching _ low).mp yes))
  · intro x low
    exact raw _ _ (LA2.Checker.Cases.refl x) low

theorem archiveCoherent
    (table : MultiArchiveTable.Table h archive cut t) : Coherent h cut t := by
  intro c e d f key left right _ _ _ _ first second
  exact ((table c e left).trans (MultiArchive.readAt first)).trans
    (((table d f right).trans (MultiArchive.readAt second)).symm)

theorem archiveJoint
    (table : MultiArchiveTable.Table h archive cut t)
    (best : MultiArchiveMax.Maximal h cut archive)
    (live : Stable.Live (names h) (chart selector) p s)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) :
    GlobalFiniteTable h p s cut t :=
  ⟨fun _ _ admitted small => archiveLocal table best live formed admitted small,
    archiveCoherent table⟩

/-- This theorem uses original Live. It does not silently replace
that premise by the newly proposed strict-tail Live. -/
theorem oldJoint
    (live : Stable.Live (names h) (chart selector) p s)
    (formed : ∀ c e, mark p c e ∨ mark s c e → WF c) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t := by
  obtain ⟨archive,best⟩ := MultiArchiveMax.complete h cut
  obtain ⟨t,table⟩ := MultiArchiveTable.complete h archive cut
  exact ⟨t,archiveJoint table best live formed⟩

/-- A real joint base for the new masks, with one table answering all
bounded assignments. The source mask may have any internal challenge. -/
theorem atomicJoint (source : Mask h b p s) (onlyAtoms : AtomicSupport p s) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t :=
  oldJoint (atomicOriginalLive source onlyAtoms)
    (fun _ _ hit => source.formed hit) cut

theorem lowJoint (source : Mask h b p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → RankSlice.Family (num 16) c)
    (cut : M) : ∃ t, GlobalFiniteTable h p s cut t :=
  atomicJoint source (belowAtomic source below) cut

theorem clippedJoint (source : Mask h b p s)
    (left : RankSlice.Slice p (num 16) u) (right : RankSlice.Slice s (num 16) v)
    (cut : M) : ∃ t, GlobalFiniteTable h u v cut t :=
  lowJoint (source.clip left right)
    (fun _ _ hit => hit.elim left.member right.member) cut

theorem Live.atomicJoint (source : Live h p s) (onlyAtoms : AtomicSupport p s) (cut : M) :
    ∃ t, GlobalFiniteTable h p s cut t :=
  oldJoint (source.atomicOriginal onlyAtoms) (fun _ _ hit => source.formed hit) cut

theorem Live.lowJoint (source : Live h p s)
    (below : ∀ c e, mark p c e ∨ mark s c e → RankSlice.Family (num 16) c)
    (cut : M) : ∃ t, GlobalFiniteTable h p s cut t :=
  source.atomicJoint (source.belowAtomic below) cut

theorem Live.clippedJoint (source : Live h p s)
    (left : RankSlice.Slice p (num 16) u) (right : RankSlice.Slice s (num 16) v)
    (cut : M) : ∃ t, GlobalFiniteTable h u v cut t :=
  (source.clip left right).lowJoint
    (fun _ _ hit => hit.elim left.member right.member) cut

#print axioms Live.clippedJoint
#print axioms archiveLocal
#print axioms oldJoint
#print axioms atomicJoint
#print axioms clippedJoint
end LTF.RULES.RankTail
