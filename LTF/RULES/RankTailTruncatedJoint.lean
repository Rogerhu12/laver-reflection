import LTF.RULES.RankTailFiniteCatalogue
import LTF.RULES.RankTailAtomicResponses
import LTF.RULES.RankTailMajorWindow

/-! Reconstruct one actual joint table from lower-major rows at
the finite query prefix. The reading's truncation boundary can be
strictly larger than the response support's R-slice. The final Mask
challenge is the fixed goal cutoff, not the larger response cutoff. -/
namespace LTF.RULES.RankTail.Truncate
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p s r boundary cut c e t z : M}

def LowAt (P : M → Prop) (h boundary cut : M) :=
  ∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
    LowInstances P e boundary (S c) ∧
    LowDistribution P e boundary (S c) ∧ LowSelf P e boundary (S c)

/-- This is the shared pair-code construction underlying finite
catalogue completion. It needs only the three lower-major families
at each actual query, not satisfaction of an entire catalogue. -/
theorem jointFromLow (predicate : Definable P)
    (atomic : ∀ e, AtomicAt P e)
    (laws : LowAt P h boundary cut)
    (closed : RankPersistent.Closed boundary p s)
    (signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) cut →
      (mark p c e → Read P c e) ∧ (mark s c e → ¬ Read P c e)) :
    ∃ t, GlobalFiniteTable h p s cut t ∧
      (∀ c e, lt (pair c e) cut →
        (mark t c e ↔ Read (Terminal P boundary) c e)) ∧
      ∀ c e, lt (pair c e) cut → RankBoolean.Hull boundary c →
        (mark t c e ↔ Read P c e) := by
  let R := fun index : M => lt index cut ∧
    ∃ c e, index = pair c e ∧ Read (Terminal P boundary) c e
  have defined : Definable R := by
    unfold Definable R
    apply dp_and
    · exact dp_lt (dt_var 0) (dt_const cut)
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (Truncate.defined (terminalDefined predicate boundary))
        (dt_var 1) (dt_var 0))
  obtain ⟨t,bits,_⟩ := Names.code_of defined cut (fun _ yes => yes.1)
  have marked (c e : M) :
      mark t c e ↔ lt (pair c e) cut ∧ Read (Terminal P boundary) c e := by
    constructor
    · intro yes
      obtain ⟨small,a,f,equal,value⟩ := (bits (pair c e)).mp yes
      have parts := pair_inj equal
      refine ⟨small,?_⟩
      simpa only [parts.1,parts.2] using value
    · rintro ⟨small,value⟩
      exact (bits (pair c e)).mpr ⟨small,c,e,rfl,value⟩
  have matching (c e : M) (small : lt (pair c e) cut) :
      mark t c e ↔ Read (Terminal P boundary) c e :=
    ⟨fun yes => ((marked c e).mp yes).2,
      fun yes => (marked c e).mpr ⟨small,yes⟩⟩
  have table : GlobalFiniteTable h p s cut t := by
    constructor
    · intro c e admitted small
      obtain ⟨instances,distributions,own⟩ := laws c e admitted small
      have localSigns : ∀ d, lt d (S c) →
          (mark p d e → Read P d e) ∧ (mark s d e → ¬ Read P d e) := by
        intro d below
        exact signs d e admitted
          (MultiArchiveMax.pointSmall (lt_succ.mp below) small)
      obtain ⟨value,family,reads,_⟩ :=
        complete predicate (atomic e) instances distributions own closed localSigns
      refine ⟨value,family,?_⟩
      intro d below
      exact (reads d below).trans
        (matching d e (MultiArchiveMax.pointSmall (lt_succ.mp below) small)).symm
    · intro c e d f key left right _ _ _ _ first second
      exact (matching c e left).trans
        (((readAt first).trans (readAt second).symm).trans (matching d f right).symm)
  exact ⟨t,table,matching,fun c e small member =>
    (matching c e small).trans (lowerRead predicate member)⟩

/-- The lower-window statements are consumed at their literal
source-pair locations. The goal cutoff is fixed independently of
the larger response that supplied the source masks. -/
theorem lowAtFromWindows {plan : M}
    (earlier : ∀ q, lt q boundary → MajorWindow.Valid P h plan q)
    (room : ∀ q, lt q boundary → ∀ window, Lookup plan q window → le cut window) :
    LowAt P h boundary cut := by
  intro c e admitted small
  exact MajorWindow.lowAt earlier
    (fun q lower window read => lt_of_lt_of_le small (room q lower window read)) admitted

/-- Truncation preserves both real atomic relations at every degree
boundary. No inequality such as 16 <= boundary is needed here. -/
theorem codedAtomic (code boundary : M) (shape : AtomicPrefix.Atomic c) :
    Read (Terminal (Coded.Terminal code) boundary) c e ↔ AtomicPrefix.Value c e := by
  obtain ⟨i,j,equal | equal⟩ := shape
  · subst c
    obtain ⟨key,graph⟩ := Key.total e (atom 0 i j) (num 0)
    have ordinaryKey : ¬ Universal key := by
      obtain ⟨a,b,rfl,_,_⟩ := graph.eq
      rintro ⟨x,y,clash⟩
      have impossible : (0 : Nat) = 4 := num_inj.mp (pair_inj clash).1
      cases impossible
    have before := Coded.readLeaf (z := code) ⟨i,j,.inl rfl⟩ graph
    have after := Coded.readLeaf (z := num 0) ⟨i,j,.inl rfl⟩ graph
    exact (ordinary (Coded.terminalDefined code) ⟨i,j,.inl rfl⟩ graph ordinaryKey).trans
      (before.trans ((Coded.terminalOrdinary ordinaryKey).trans
        ((Coded.terminalOrdinary (z := num 0) ordinaryKey).symm.trans after.symm)))
  · subst c
    obtain ⟨key,graph⟩ := Key.total e (atom 1 i j) (num 0)
    have ordinaryKey : ¬ Universal key := by
      obtain ⟨a,b,rfl,_,_⟩ := graph.mem
      rintro ⟨x,y,clash⟩
      have impossible : (1 : Nat) = 4 := num_inj.mp (pair_inj clash).1
      cases impossible
    have before := Coded.readLeaf (z := code) ⟨i,j,.inr (.inl rfl)⟩ graph
    have after := Coded.readLeaf (z := num 0) ⟨i,j,.inr (.inl rfl)⟩ graph
    exact (ordinary (Coded.terminalDefined code) ⟨i,j,.inr (.inl rfl)⟩ graph ordinaryKey).trans
      (before.trans ((Coded.terminalOrdinary ordinaryKey).trans
        ((Coded.terminalOrdinary (z := num 0) ordinaryKey).symm.trans after.symm)))

/-- One finite atomic Family is constructed at goalCut. The actual
Mask may have been obtained at a much larger challenge. Its exact
R-slices are unchanged, while the reading may be truncated above R
so that a newly raised degree-R universal is not removed again. -/
theorem atomicFamilyFromLow
    {actualChallenge seedP seedS u v goalCut code : M}
    (source : Mask h actualChallenge p s)
    (enough : le goalCut actualChallenge)
    (keep : Free.Includes seedP seedS p s)
    (left : RankSlice.Slice p r u) (right : RankSlice.Slice s r v)
    (bigger : le r boundary)
    (laws : LowAt (Coded.Terminal code) h boundary goalCut)
    (signs : ∀ c e, Assignment.Admissible (names h) e →
      lt (pair c e) goalCut →
      (mark u c e → Read (Coded.Terminal code) c e) ∧
      (mark v c e → ¬ Read (Coded.Terminal code) c e)) :
    ∃ fresh, AtomicResponses.Family h r seedP seedS goalCut fresh ∧
      (∀ c e, lt (pair c e) goalCut →
        (mark fresh c e ↔ Read (Terminal (Coded.Terminal code) boundary) c e)) ∧
      ∀ c e, lt (pair c e) goalCut → RankBoolean.Hull boundary c →
        (mark fresh c e ↔ Read (Coded.Terminal code) c e) := by
  have closed : RankPersistent.Closed boundary u v :=
    fun c e hit => (RankPersistent.closed left right c e hit).mono bigger
  obtain ⟨fresh,table,matching,preserved⟩ :=
    jointFromLow (Coded.terminalDefined code) (Coded.atomicAt code) laws closed signs
  have atoms : AtomicResponses.AtomicTable h goalCut fresh := by
    intro c e shape admitted small
    exact (matching c e small).trans (codedAtomic code boundary shape)
  exact ⟨fresh,⟨⟨p,s,u,v,weakenBound source enough,keep,left,right,table⟩,atoms⟩,
    matching,preserved⟩

#print axioms jointFromLow
#print axioms lowAtFromWindows
#print axioms codedAtomic
#print axioms atomicFamilyFromLow
end LTF.RULES.RankTail.Truncate
