import LTF.RULES.RankTailFirstUniversal
import LTF.RULES.RankTailActualTruth
import LTF.RULES.RankTailZeroJoint
import LTF.RULES.RankTailLocalize
import LTF.RULES.RankTailGen
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.DistRank

/-! A response relative to an actual extendible atomic family need not
supply a new positive-parent certificate. The stable prefix below has
all universals false. Its true guard is the negation of forall 0 (0=0),
and its genuine positive source is forall 1 (guard -> guard).

The construction of the family and response is unconditional.
The exclusion of a positive target is stated with precisely the lower
Joint premise used to compare two persistent certificates. -/
namespace LTF.RULES.RankTail.ResponseTrap
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r p s k t : M}

def body : M := negCode (FirstUniversal.root (M := M))
def parentBody : M := atom 3 body body
def parent : M := atom 4 (num 1) parentBody
def target : M := atom 4 (num 1) body

theorem bodyWF : WF (body (M := M)) :=
  RawTree.wfNegIntro FirstUniversal.rootWF

theorem parentBodyWF : WF (parentBody (M := M)) :=
  RawTree.wfImpIntro bodyWF bodyWF

theorem bodyAbsent : Absent (num 1) (body (M := M)) := by
  have different : (num 1 : M) ≠ num 0 := by
    intro same
    have bad : (1 : Nat) = 0 := num_inj.mp same
    cases bad
  exact RawTree.absentNegIntro
    (RawTree.absentAllIntro (num 0) (RawTree.absentEqIntro different different))

private theorem zeroMark (c e : M) : ¬ mark (num 0 : M) c e :=
  fun hit => not_lt_zero _ (Names.bit_lt hit)

private theorem identityForce (p s e : M) :
    LocalForces p s (parentBody (M := M)) e True := by
  intro t table
  exact iff_of_true
    ((table.1.imp (lt_succ_self (parentBody (M := M)))).mpr (fun yes => yes))
    trivial

private theorem parentRow (h b p e : M) :
    Row h b p (num 0) (parent (M := M)) e := by
  refine ⟨RawTree.wfAllIntro (num 1) parentBodyWF,
    ⟨num 1,parentBody,.inr (.inr rfl)⟩,?_,?_⟩
  · intro i j x y _ _
    constructor
    · intro equal
      have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
      cases bad
    · intro equal
      have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
      cases bad
  · intro i child rank equal _
    have binder : (num 1 : M) = i := (pair_inj (pair_inj equal).2).1
    have childEq : (parentBody (M := M)) = child :=
      (pair_inj (pair_inj (pair_inj equal).2).2).1
    subst i child
    constructor
    · intro _ value _ _
      obtain ⟨updated,next⟩ := Choice.nextExists e (num 1) value
      obtain ⟨u,left⟩ := RankSlice.clip p rank
      obtain ⟨v,right⟩ := RankSlice.clip (num 0) rank
      exact ⟨updated,next,u,v,left,right,identityForce u v updated⟩
    · exact fun hit => (zeroMark parent e hit).elim

/-- This singleton is a real Mask at every internal challenge. -/
theorem source (h : M) :
    ∃ p, (∀ c e, mark p c e ↔ c = parent ∧ e = num 0) ∧
      ∀ b, Mask h b p (num 0) := by
  obtain ⟨p,records⟩ := Diagonal.singleton (parent (M := M)) (num 0)
  refine ⟨p,records,?_⟩
  intro b c e hit
  rcases hit with positive | negative
  · obtain ⟨code,env⟩ := (records c e).mp positive
    subst c e
    exact parentRow h b p (num 0)
  · exact (zeroMark c e negative).elim

private theorem sourceClip
    (records : ∀ c e, mark p c e ↔ c = parent ∧ e = num 0)
    (rank : Degree (parent (M := M)) r) :
    RankSlice.Slice p r (num 0) := by
  intro c e
  constructor
  · exact fun hit => (zeroMark c e hit).elim
  · rintro ⟨hit,_,q,other,small⟩
    obtain ⟨code,_⟩ := (records c e).mp hit
    subst c
    rw [KeyDegree.unique other rank] at small
    exact (lt_irrefl _ small).elim

private theorem zeroSlice (r : M) : RankSlice.Slice (num 0 : M) r (num 0) :=
  fun c e => ⟨fun hit => (zeroMark c e hit).elim,fun hit => hit.1⟩

def AllFalse (cut t : M) :=
  ∀ i a e, lt (pair (atom 4 i a) e) cut → ¬ mark t (atom 4 i a) e

theorem allFalseDefined : Definable₂ (AllFalse (M := M)) := by
  unfold Definable₂ AllFalse
  apply dp_all
  apply dp_all
  apply dp_all
  have code : DT (fun ρ : Fin 5 → M => atom 4 (ρ 2) (ρ 1)) :=
    dt_pair (dt_const (num 4))
      (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_const (num 0))))
  exact dp_imp (dp_lt (dt_pair code (dt_var 0)) (dt_var 3))
    (dp_not (dp_mark (dt_var 4) code (dt_var 0)))

def ZeroFamily (h r p cut t : M) :=
  AtomicResponses.Family h r p (num 0) cut t ∧ AllFalse cut t

theorem zeroDefined (h r p : M) : Definable₂ (ZeroFamily h r p) := by
  unfold Definable₂ ZeroFamily
  exact dp_and
    (app₂ (AtomicResponses.familyDefined h r p (num 0)) (dt_var 0) (dt_var 1))
    (app₂ allFalseDefined (dt_var 0) (dt_var 1))

theorem zeroClosed (h r p : M) : ExtendibleTables.Closed (ZeroFamily h r p) := by
  intro cut later table small good
  exact ⟨good.1.restrict small,
    fun i a e point => good.2 i a e (lt_of_lt_of_le point small)⟩

private theorem actualAtoms {cut table : M} (atoms : Coded.TableAtoms h cut table) :
    AtomicResponses.AtomicTable h cut table := by
  intro c e shape typed small
  obtain ⟨i,j,equal | equal⟩ := shape
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact ((atoms i j e x y typed left right).1 small).trans
      (Coded.equality (num 0) left right).symm
  · subst c
    obtain ⟨x,left⟩ := Diagonal.existsLookup e i
    obtain ⟨y,right⟩ := Diagonal.existsLookup e j
    exact ((atoms i j e x y typed left right).2 small).trans
      (Coded.membership (num 0) left right).symm

theorem zeroInhabited
    (records : ∀ c e, mark p c e ↔ c = parent ∧ e = num 0)
    (rank : Degree (parent (M := M)) r)
    (masks : ∀ b, Mask h b p (num 0)) (cut : M) :
    ∃ t, ZeroFamily h r p cut t := by
  obtain ⟨t,table,atoms,heads⟩ :=
    Coded.zeroJoint (Mask.empty h cut)
      (fun c e hit => (zeroMark c e hit).elim) cut
  refine ⟨t,⟨⟨p,num 0,num 0,num 0,masks cut,
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,
    sourceClip records rank,zeroSlice r,table⟩,actualAtoms atoms⟩,heads⟩

private theorem trueBody
    (good : ZeroFamily h r p k t)
    (small : lt (pair (body (M := M)) (num 0)) k) :
    mark t (body (M := M)) (num 0) := by
  have typed : Assignment.Admissible (names h) (num 0) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  obtain ⟨a,d,u,v,_,_,_,_,table⟩ := good.1.1
  obtain ⟨code,checked,matching⟩ := table.1 body (num 0) typed small
  have innerSmall : lt (FirstUniversal.root (M := M)) (S (body (M := M))) :=
    lt_trans (Choice.negSmall _) (lt_succ_self _)
  have pointSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.negSmall (FirstUniversal.root (M := M)))) small
  have absent : ¬ bit code (FirstUniversal.root (M := M)) := by
    intro yes
    exact good.2 (num 0) (atom 0 (num 0) (num 0)) (num 0) pointSmall
      ((matching _ innerSmall).mp yes)
  exact (matching body (lt_succ_self _)).mp
    ((checked.1.neg (lt_succ_self (body (M := M)))).mpr absent)

/-- The family, its stable history and its genuine positive source
are all constructed. The responding target is false in this same
history. No arbitrary Boolean assignment is passed off as a table. -/
theorem actualCounter (h : M) :
    ∃ p r q k t,
      Degree (parent (M := M)) r ∧ Degree (target (M := M)) q ∧ lt q r ∧
      (∀ c e, mark p c e ↔ c = parent ∧ e = num 0) ∧
      (∀ b, Mask h b p (num 0)) ∧
      AtomicResponses.Family h r p (num 0) k t ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r p (num 0)) k t ∧
      AllFalse k t ∧
      lt (pair (target (M := M)) (num 0)) k ∧
      ¬ mark t (target (M := M)) (num 0) ∧
      mark t (body (M := M)) (num 0) ∧
      RelativeResponses.Responds (AtomicResponses.Family h r p (num 0))
        h k t (num 1) body (num 0) := by
  obtain ⟨p,records,masks⟩ := source h
  obtain ⟨r,rank⟩ := KeyDegree.total (parent (M := M))
  obtain ⟨q,targetRank⟩ := KeyDegree.total (target (M := M))
  let k := S (pair (target (M := M)) (num 0))
  obtain ⟨t,good,stable⟩ := ExtendibleTables.complete
    (zeroDefined h r p) (zeroClosed h r p)
    (zeroInhabited records rank masks) k
  have fullStable := stable.map (fun _ _ value => value.1)
  have targetSmall : lt (pair (target (M := M)) (num 0)) k := lt_succ_self _
  have bodySmall : lt (pair (body (M := M)) (num 0)) k :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 4 (num 1) body)) targetSmall
  have yes := trueBody good bodySmall
  have hit : mark p (parent (M := M)) (num 0) := (records _ _).mpr ⟨rfl,rfl⟩
  have typed : Assignment.Admissible (names h) (num 0) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  have response : AtomicResponses.Responds h r p (num 0) k t
      (num 1) parentBody (num 0) :=
    AtomicResponses.parentResponds hit rank typed
  have dropped := response.drop bodyWF bodyAbsent typed bodySmall yes
  exact ⟨p,r,q,k,t,rank,targetRank,DistRank.targetBelow rank targetRank,
    records,masks,good.1,fullStable,good.2,targetSmall,
    good.2 (num 1) body (num 0) targetSmall,yes,dropped⟩

theorem distribution :
    FiniteCut.Clause (parent (M := M)) (atom 3 body target) :=
  .inr (.inl ⟨num 1,body,body,rfl,rfl,bodyWF,bodyWF,bodyAbsent⟩)

private theorem nextNil (i : M) :
    Choice.Next (num 0 : M) i (num 1) (num 0) :=
  ⟨⟨Assignment.nilValue i,fun _ _ _ old => old⟩,
    fun u lower _ => not_lt_zero u lower⟩

/-- A genuine positive certificate for the inner reflexive universal
is independent of the all-false table used in actualCounter. -/
theorem positiveRoot (h : M) :
    ∃ p, RankedLive h (S (num 8240)) p (num 0) ∧
      mark p (FirstUniversal.root (M := M)) (num 0) := by
  have wf : WF (atom 0 (num 0 : M) (num 0)) :=
    RawTree.wfEqIntro (num 0) (num 0)
  have good (value : M) (_ : names h value) (updated : M)
      (_ : Choice.Next (num 0) (num 0) value updated) (b : M) :
      ∃ p s, Mask h b p s ∧ RankPersistent.Closed (num 8240) p s ∧
        LocalForces p s (atom 0 (num 0) (num 0)) updated True := by
    refine ⟨num 0,num 0,Mask.empty h b,?_,?_⟩
    · intro c e hit
      exact hit.elim (fun yes => (zeroMark c e yes).elim)
        (fun no => (zeroMark c e no).elim)
    · intro t table
      exact iff_of_true
        (table.logical (LA2.Checker.Cases.refl (num 0)) (lt_succ_self _)) trivial
  obtain ⟨p,_,hit,_,ranked⟩ :=
    genLower wf FirstUniversal.rootDegree good
  exact ⟨p,ranked,hit⟩

theorem rootBelowTarget (rank : Degree (target (M := M)) r) :
    lt (num 8240) r := by
  obtain ⟨bodyRank,measured⟩ := KeyDegree.total (body (M := M))
  obtain ⟨rootRank,inner,lower⟩ := KeyDegree.negative measured
  rw [KeyDegree.unique inner FirstUniversal.rootDegree] at lower
  exact lt_trans lower (KeyDegree.forallBody bodyWF rank measured)

/-- The remaining completion hypothesis is explicit and is only at
the target's strict degree. It is not asserted by actualCounter. -/
theorem noPositiveTarget (rank : Degree (target (M := M)) r)
    (joint : Joint h r) (live : Live h p s) :
    ¬ mark p (target (M := M)) (num 0) := by
  intro positive
  have typed : Assignment.Admissible (names h) (num 0) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  obtain ⟨u,v,lower,forced⟩ := positiveBody live positive rank
    (Assignment.defaultDomain h) (nextNil (num 1))
  obtain ⟨a,rootLive,rootHit⟩ := positiveRoot h
  have rootAtRank : RankedLive h r a (num 0) := by
    intro b
    obtain ⟨c,d,mask,keep,closed⟩ := rootLive b
    exact ⟨c,d,mask,keep,fun code env hit =>
      (closed code env hit).mono (succ_le_of_lt (rootBelowTarget rank))⟩
  obtain ⟨c,d,combined,left,right⟩ := lower.merge rootAtRank
  obtain ⟨t,table⟩ :=
    localCompletion (fun cut => joint c d combined cut) typed (S (body (M := M)))
  have bodyTrue : bit t (body (M := M)) :=
    ((forced.mono left) t table).mpr trivial
  have innerSmall : lt (FirstUniversal.root (M := M)) (S (body (M := M))) :=
    lt_trans (Choice.negSmall _) (lt_succ_self _)
  have rootTrue := (table.1.2 _ innerSmall).1 (right.1 _ _ rootHit)
  exact (table.1.neg (lt_succ_self (body (M := M)))).mp bodyTrue rootTrue

#print axioms source
#print axioms actualCounter
#print axioms positiveRoot
#print axioms noPositiveTarget
end LTF.RULES.RankTail.ResponseTrap
