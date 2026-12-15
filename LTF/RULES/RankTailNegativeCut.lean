import LTF.RULES.RankTailNegativeLiteral
import LTF.RULES.RankTailNegative
import LTF.RULES.RankTailQuantifierFree
import LTF.RULES.RankTailSourceDescent

/-! An actual forced negative universal literal supplies a selected
counterquery in one common table. For a quantifier-free body this
counterquery gives genuine lower-degree negative certificates.
Only the initial table is obtained from Joint at the old support
rank; the returned negative support has the actual universal rank. -/
namespace LTF.RULES.RankTail.NegativeLiteral
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h challenge p s i a e cut table value updated : M}

/-- This is a real selector counter, not a response extracted from
a freely false universal bit. If no negative source is present, the
selected value is the assignment's own current binder value. -/
theorem selectedCounter
    (source : Mask h challenge p s)
    (forced : LocalForces p s (negCode (atom 4 i a)) e True)
    (wf : WF a) (typed : Assignment.Admissible (names h) e)
    (joint : GlobalFiniteTable h p s cut table)
    (point : lt (pair (negCode (atom 4 i a)) e) cut)
    (coverage : ∀ value updated, chart selector i a e value →
      Next e i value updated → lt (pair a updated) cut) :
    ∃ value updated, names h value ∧ chart selector i a e value ∧
      Next e i value updated ∧ ¬ mark table a updated := by
  by_cases negative : mark s (atom 4 i a) e
  · obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 i a)
    obtain ⟨value,domain,allowed,updated,next,u,v,left,right,body⟩ :=
      ((source (atom 4 i a) e (.inr negative)).2.2.2
        i a degree rfl rank).2 negative
    have full : LocalForces p s a updated False :=
      body.mono ⟨fun _ _ hit => left.forget hit,
        fun _ _ hit => right.forget hit⟩
    exact ⟨value,updated,domain,allowed,next,fun yes =>
      (joint.forces (Assignment.preserves typed domain next.1)
        (coverage value updated allowed next) full).mp yes⟩
  · obtain ⟨row,actual,matching⟩ :=
      joint.1 (negCode (atom 4 i a)) e typed point
    have bodySmall : lt a (S (negCode (atom 4 i a))) :=
      lt_trans (Choice.rightSmall 4 i a)
        (lt_trans (Choice.negSmall (atom 4 i a)) (lt_succ_self _))
    have denied : ¬ mark table a e := by
      intro yes
      exact negative (forced.negativeLiteralOrigin
        (fun c hit => source.leaf (.inl hit)) actual
        ((matching a bodySmall).mpr yes))
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup e i
    obtain ⟨updated,next⟩ := Choice.nextExists e i value
    have domain := typed i value lookup
    have allowed := Tower.available i a e i value lookup
    have updatedTyped := Assignment.preserves typed domain next.1
    have same : Key.Reads (num 0) a e updated := by
      intro j _ _ z
      by_cases atBinder : j = i
      · subst j
        exact ⟨fun old => Diagonal.unique lookup old ▸ next.1.1,
          fun fresh => Diagonal.unique next.1.1 fresh ▸ lookup⟩
      · exact (SubstitutionEnv.away next.1 atBinder).symm
    obtain ⟨key,original⟩ := Key.total e a (num 0)
    obtain ⟨other,changed⟩ := Key.total updated a (num 0)
    have equal := Key.agreement wf (fun _ => Iff.rfl) same original changed
    have bodyPoint := MultiArchiveMax.pointSmall
      (le_of_lt (lt_trans (Choice.rightSmall 4 i a)
        (Choice.negSmall (atom 4 i a)))) point
    have coherent := joint.2 a e a updated key bodyPoint
      (coverage value updated allowed next) wf wf typed updatedTyped
      original (equal.symm ▸ changed)
    exact ⟨value,updated,domain,allowed,next,fun yes => denied (coherent.mpr yes)⟩

/-- One actually false quantifier-free body at a permitted witness
constructs the full negative singleton, with every challenge answered
by real masks strictly below the universal at the body step. -/
theorem fromValue {degree : M}
    (member : QuantifierFree.Form a) (rank : Degree (atom 4 i a) degree)
    (domain : names h value) (allowed : chart selector i a e value)
    (next : Next e i value updated) (denied : ¬ AtomicPrefix.Value a updated) :
    ∃ negative, RankedLive h (S degree) (num 0) negative ∧
      mark negative (atom 4 i a) e ∧
      LocalForces (num 0) negative (atom 4 i a) e False := by
  have bad (b : M) : ∃ p s, Mask h b p s ∧
      RankPersistent.Closed degree p s ∧ LocalForces p s a updated False := by
    obtain ⟨p,s,signs⟩ := AtomicPrefix.collect (S (pair a updated))
    have forcing := QuantifierFree.atomicForce member signs.covers
    refine ⟨p,s,signs.mask h b,signs.closed (universalDegreeLower rank),?_⟩
    intro row table
    exact (forcing row table).trans (iff_of_false denied id)
  obtain ⟨negative,_,marked,forced,ranked⟩ :=
    negativeLower (QuantifierFree.formed member) rank domain allowed next bad
  exact ⟨negative,ranked,marked,forced⟩

variable {bound degree : M}

/-- This cut starts with a genuine persistent negative-literal
force. It does not apply to arbitrary eventual truth of that literal
in a separately chosen history. The only completion premise concerns
the given old support rank. -/
theorem rankCut
    (source : RankedLive h bound p s) (joint : Joint h bound)
    (large : le (num 16) bound)
    (forced : LocalForces p s (negCode (atom 4 i a)) e True)
    (member : QuantifierFree.Form a) (rank : Degree (atom 4 i a) degree)
    (typed : Assignment.Admissible (names h) e) :
    ∃ negative, RankedLive h (S degree) (num 0) negative ∧
      mark negative (atom 4 i a) e ∧
      LocalForces (num 0) negative (atom 4 i a) e False := by
  obtain ⟨box,_,boxed⟩ := SourceFailure.negativeQueryBox i a e
  let cut := add box (S (pair (negCode (atom 4 i a)) e))
  have inside : lt (pair (negCode (atom 4 i a)) e) cut :=
    lt_of_lt_of_le (lt_succ_self _)
      (le_add_left box (S (pair (negCode (atom 4 i a)) e)))
  have coverage : ∀ value updated, chart selector i a e value →
      Next e i value updated → lt (pair a updated) cut := by
    intro value updated allowed next
    exact lt_of_lt_of_le
      (MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 4 i a))
        (boxed value updated allowed next))
      (le_add_right box (S (pair (negCode (atom 4 i a)) e)))
  obtain ⟨table,family,_⟩ := AtomicResponses.complete source.live joint large cut
  obtain ⟨actualP,actualS,u,v,mask,keep,left,right,common⟩ := family.1
  have included : Free.Includes p s u v := by
    constructor
    · intro c f hit
      exact left.keeps (source.closed c f (.inl hit)) (keep.1 c f hit)
    · intro c f hit
      exact right.keeps (source.closed c f (.inr hit)) (keep.2 c f hit)
  obtain ⟨value,updated,domain,allowed,next,denied⟩ :=
    selectedCounter (mask.clip left right) (forced.mono included)
      (QuantifierFree.formed member) typed common inside coverage
  have bodyFalse : ¬ AtomicPrefix.Value a updated := by
    intro yes
    exact denied ((QuantifierFree.actualRead common family.2 member
      (Assignment.preserves typed domain next.1)
      (coverage value updated allowed next)).mpr yes)
  exact fromValue member rank domain allowed next bodyFalse

#print axioms selectedCounter
#print axioms fromValue
#print axioms rankCut
end LTF.RULES.RankTail.NegativeLiteral
