import LTF.RULES.RankTailPositiveSaturation
import LTF.RULES.RankTailPositiveCut

/-! One genuine original-family table simultaneously validates the
covered distribution goals with positive Boolean-universal right
bodies. Existing lower positive certificates are collected first.
The same-table guard then produces a certificate already represented
in that finite collection. No separate table is selected per goal. -/
namespace LTF.RULES.RankTail.LowerPositive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS : M}

theorem positiveDistribution
    (seed : Live h seedP seedS) (joint : Joint h r)
    (large : le (num 16) r) (cut : M) :
    ∃ table, AtomicResponses.Family h r seedP seedS cut table ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r seedP seedS) cut table ∧
      ∀ i a b e degree,
        mark seedP (atom 4 i (atom 3 a b)) e →
        Degree (atom 4 i (atom 3 a b)) degree → le degree r →
        WF a → Absent i a → PositiveForm.Form b →
        Assignment.Admissible (names h) e →
        lt (pair (atom 3 a (atom 4 i b)) e) cut →
          mark table (atom 3 a (atom 4 i b)) e := by
  obtain ⟨records,p,s,table,selected,_,_,old,added,family,stable,original,originalStable⟩ :=
    saturatedFamily seed joint large cut
  refine ⟨table,original,originalStable,?_⟩
  intro i a b e degree marked rank below wa absent member typed small
  apply (AtomicResponses.prefixImplication stable typed small).mpr
  intro condition
  have leftSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 i b))) small
  have targetSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 i b))) small
  obtain ⟨one,certificate,asserted⟩ :=
    PositiveForm.distributionParent
      (AtomicResponses.familyDefined h r p s)
      (AtomicResponses.familyClosed h r p s)
      (h := h) (ceiling := r) (seedP := p) (seedS := s)
      (fun _ _ good => good) stable (old.1 _ _ marked) rank below
      wa absent member typed leftSmall condition
  have available : Available h r (atom 4 i b) e := by
    refine ⟨one,?_,asserted⟩
    intro challenge
    obtain ⟨u,v,mask,keep,confined⟩ := certificate challenge
    exact ⟨u,v,mask,keep,fun c f hit => (confined c f hit).mono below⟩
  have collected : mark records (atom 4 i b) e :=
    (selected _ _).mpr ⟨targetSmall,available⟩
  have targetMember : RankSlice.Family r (atom 4 i b) := by
    obtain ⟨witness,live,hit⟩ := available
    exact live.closed _ _ (.inl hit)
  obtain ⟨actualP,actualS,u,v,_,keep,left,_,localTable⟩ := family.1
  have retained : mark u (atom 4 i b) e :=
    left.keeps targetMember (keep.1 _ _ (added.1 _ _ collected))
  exact (localTable.asserts typed targetSmall).1 retained

#print axioms positiveDistribution
end LTF.RULES.RankTail.LowerPositive
