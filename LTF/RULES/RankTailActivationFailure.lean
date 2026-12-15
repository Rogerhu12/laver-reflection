import LTF.RULES.RankTailTruncatedJoint
import LTF.RULES.RankTailResponseSaturation

/-! New guards cannot in general be returned to the old prefix's
response predicate. The counterexample has an actual persistent
atomic family and a genuine positive parent at every challenge.
Its newly activated target is above the raised node's degree. -/
namespace LTF.RULES.RankTail.ActivationFailure
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (Responds)
variable {M : Type} [Ops M] [IsPA M]

def truth : M := atom 0 (num 0) (num 0)
def raised : M := atom 4 (num 1) truth
def targetBody : M := atom 3 truth raised
def parentBody : M := atom 3 raised targetBody
def parent : M := atom 4 (num 2) parentBody
def target : M := atom 4 (num 2) targetBody

private theorem truthWF : WF (truth (M := M)) :=
  RawTree.wfEqIntro (num 0) (num 0)
private theorem raisedWF : WF (raised (M := M)) :=
  RawTree.wfAllIntro (num 1) truthWF
private theorem targetBodyWF : WF (targetBody (M := M)) :=
  RawTree.wfImpIntro truthWF raisedWF
private theorem parentBodyWF : WF (parentBody (M := M)) :=
  RawTree.wfImpIntro raisedWF targetBodyWF

private theorem zeroMark (c e : M) : ¬ mark (num 0 : M) c e :=
  fun hit => not_lt_zero _ (Names.bit_lt hit)

private theorem zeroTrunc (r : M) :
    Truncate.Terminal (Coded.Terminal (num 0 : M)) r =
      Coded.Terminal (num 0 : M) := by
  funext key
  apply propext
  constructor
  · exact fun yes => yes.1
  · intro yes
    exact ⟨yes,.inl (Coded.atomicNotUniversal (Coded.zeroTerminal.mp yes))⟩

private theorem noHead (i a e : M) :
    ¬ Truncate.Read (Coded.Terminal (num 0 : M)) (atom 4 i a) e := by
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  intro yes
  have atomic := Coded.zeroTerminal.mp
    ((Coded.readLeaf (z := num 0) ⟨i,a,.inr (.inr rfl)⟩ graph).mp yes)
  exact Coded.atomicNotUniversal atomic (Truncate.universalKey graph)

private theorem zeroLow (h r cut : M) :
    Truncate.LowAt (Coded.Terminal (num 0 : M)) h r cut := by
  intro c e _ _
  refine ⟨?_,?_,?_⟩
  · intro x y a d q _ _ _ _ _ _
    exact (Truncate.implication (Coded.terminalDefined (num 0)) (atom 4 x a) d e).mpr
      (fun yes => (noHead x a e yes).elim)
  · intro i a b q _ _ _ _ _ _
    exact (Truncate.implication (Coded.terminalDefined (num 0))
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
      (fun yes => (noHead i (atom 3 a b) e yes).elim)
  · intro i a q _ _ _ _ yes
    exact (noHead i a e yes).elim

private theorem zeroJoint (h r cut : M) :
    ∃ t, GlobalFiniteTable h (num 0) (num 0) cut t ∧
      ∀ c e, lt (pair c e) cut →
        (mark t c e ↔ Truncate.Read (Coded.Terminal (num 0 : M)) c e) := by
  have closed : RankPersistent.Closed r (num 0 : M) (num 0) :=
    fun c e hit => hit.elim (fun yes => (zeroMark c e yes).elim)
      (fun no => (zeroMark c e no).elim)
  obtain ⟨t,table,matching,_⟩ :=
    Truncate.jointFromLow (Coded.terminalDefined (num 0))
      (Coded.atomicAt (num 0)) (zeroLow h r cut) closed
      (fun c e _ _ => ⟨fun yes => (zeroMark c e yes).elim,
        fun no => (zeroMark c e no).elim⟩)
  rw [zeroTrunc r] at matching
  exact ⟨t,table,matching⟩

private def Trace (cut t : M) :=
  ∀ index, bit t index ↔ lt index cut ∧
    ∃ c e, index = pair c e ∧
      Truncate.Read (Coded.Terminal (num 0 : M)) c e

private theorem traceExists (cut : M) : ∃ t, Trace cut t := by
  let R := fun index : M => lt index cut ∧
    ∃ c e, index = pair c e ∧
      Truncate.Read (Coded.Terminal (num 0 : M)) c e
  have dp : Definable R := by
    unfold Definable R
    apply dp_and (dp_lt (dt_var 0) (dt_const cut))
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (Truncate.defined (Coded.terminalDefined (num 0)))
        (dt_var 1) (dt_var 0))
  obtain ⟨t,records,_⟩ := Names.code_of dp cut (fun _ yes => yes.1)
  exact ⟨t,records⟩

private theorem Trace.read {cut t c e : M} (trace : Trace cut t)
    (small : lt (pair c e) cut) :
    mark t c e ↔ Truncate.Read (Coded.Terminal (num 0 : M)) c e := by
  constructor
  · intro hit
    obtain ⟨_,a,f,equal,value⟩ := (trace (pair c e)).mp hit
    have parts := pair_inj equal
    simpa only [parts.1,parts.2] using value
  · exact fun yes => (trace (pair c e)).mpr ⟨small,c,e,rfl,yes⟩

private theorem Trace.agreement {k cut t fresh : M}
    (first : Trace k t) (second : Trace cut fresh) (room : le k cut) :
    ExtendibleTables.Prefix k t fresh := by
  intro index small
  constructor
  · intro hit
    exact (second index).mpr
      ⟨lt_of_lt_of_le small room,((first index).mp hit).2⟩
  · intro hit
    exact (first index).mpr ⟨small,((second index).mp hit).2⟩

private theorem Trace.table {cut t : M} (trace : Trace cut t) (h r : M) :
    GlobalFiniteTable h (num 0) (num 0) cut t := by
  obtain ⟨old,table,matching⟩ := zeroJoint h r cut
  constructor
  · intro c e typed small
    obtain ⟨localCode,good,reads⟩ := table.1 c e typed small
    refine ⟨localCode,good,?_⟩
    intro d below
    have point := MultiArchiveMax.pointSmall (lt_succ.mp below) small
    exact (reads d below).trans ((matching d e point).trans (trace.read point).symm)
  · intro c e d f key left right _ _ _ _ first second
    exact (trace.read left).trans
      (((Truncate.readAt first).trans (Truncate.readAt second).symm).trans
        (trace.read right).symm)

private theorem Trace.atoms {cut t : M} (trace : Trace cut t) (h : M) :
    AtomicResponses.AtomicTable h cut t :=
  fun _ _ _ _ small => trace.read small

private theorem bodyTrue (p s e : M) :
    LocalForces p s (parentBody (M := M)) e True := by
  intro t table
  exact iff_of_true
    (table.logical (LA2.Checker.Cases.k raised truth raisedWF truthWF)
      (lt_succ_self (parentBody (M := M)))) trivial

private theorem parentRow (h b p e : M) :
    Row h b p (num 0) (parent (M := M)) e := by
  refine ⟨RawTree.wfAllIntro (num 2) parentBodyWF,
    ⟨num 2,parentBody,.inr (.inr rfl)⟩,?_,?_⟩
  · intro i j x y _ _
    constructor
    · intro equal
      have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
      cases bad
    · intro equal
      have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
      cases bad
  · intro i body r equal _
    have binder : (num 2 : M) = i := (pair_inj (pair_inj equal).2).1
    have bodyEq : (parentBody (M := M)) = body :=
      (pair_inj (pair_inj (pair_inj equal).2).2).1
    subst i body
    constructor
    · intro _ value _ _
      obtain ⟨f,next⟩ := Choice.nextExists e (num 2) value
      obtain ⟨u,left⟩ := RankSlice.clip p r
      obtain ⟨v,right⟩ := RankSlice.clip (num 0) r
      exact ⟨f,next,u,v,left,right,bodyTrue u v f⟩
    · exact fun hit => (zeroMark parent e hit).elim

private theorem source (h : M) :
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

private theorem sourceClip {p r : M}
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

private theorem zeroSlice (r : M) : RankSlice.Slice (num 0 : M) r (num 0) := by
  intro c e
  exact ⟨fun hit => (zeroMark c e hit).elim,fun hit => hit.1⟩

private theorem Trace.family {h r p cut t : M}
    (trace : Trace cut t)
    (records : ∀ c e, mark p c e ↔ c = parent ∧ e = num 0)
    (rank : Degree (parent (M := M)) r)
    (masks : ∀ b, Mask h b p (num 0)) :
    AtomicResponses.Family h r p (num 0) cut t := by
  exact ⟨⟨p,num 0,num 0,num 0,masks cut,
    ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩,
    sourceClip records rank,zeroSlice r,trace.table h r⟩,trace.atoms h⟩

private theorem Trace.stable {h r p k t : M}
    (trace : Trace k t)
    (records : ∀ c e, mark p c e ↔ c = parent ∧ e = num 0)
    (rank : Degree (parent (M := M)) r)
    (masks : ∀ b, Mask h b p (num 0)) :
    ExtendibleTables.Extendible (AtomicResponses.Family h r p (num 0)) k t := by
  intro cut larger
  obtain ⟨fresh,later⟩ := traceExists cut
  exact ⟨fresh,later.family records rank masks,trace.agreement later larger⟩

private theorem raisedResponds (h r p k t : M) :
    Responds h r p (num 0) k t (num 1) (truth (M := M)) (num 0) := by
  intro value updated domain next
  refine ⟨S (pair (truth (M := M)) updated),?_⟩
  intro cut fresh large good _
  obtain ⟨a,b,u,v,_,_,_,_,table⟩ := good
  have typed := Assignment.preserves
    (Assignment.admissibleNil (Assignment.defaultDomain h)) domain next.1
  exact table.logical typed (lt_of_lt_of_le (lt_succ_self _) large)
    (LA2.Checker.Cases.refl (num 0))

private theorem nextNil (i : M) :
    Choice.Next (num 0 : M) i (num 1) (num 0) :=
  ⟨⟨Assignment.nilValue i,fun _ _ _ old => old⟩,
    fun u lower _ => not_lt_zero u lower⟩

private theorem falseBody {k t : M} (trace : Trace k t)
    (small : lt (pair (targetBody (M := M)) (num 0)) k) :
    ¬ mark t (targetBody (M := M)) (num 0) := by
  intro hit
  have implication := (Truncate.implication (Coded.terminalDefined (num 0))
    (truth (M := M)) raised (num 0)).mp ((trace.read small).mp hit)
  have yes : Truncate.Read (Coded.Terminal (num 0 : M)) truth (num 0) :=
    (Coded.equality (num 0) (Assignment.nilValue (num 0))
      (Assignment.nilValue (num 0))).mpr rfl
  exact noHead (num 1) truth (num 0) (implication yes)

/-- The premises are witnessed, rather than a hypothetical prefix.
The old predicate rejects the newly activated body's response even
though both the original positive parent and the raised head have
responses relative to this same prefix. -/
theorem actualBoundary (h : M) :
    ∃ p r k t,
      Degree (parent (M := M)) r ∧
      (∀ c e, mark p c e ↔ c = parent ∧ e = num 0) ∧
      (∀ b, Mask h b p (num 0)) ∧
      AtomicResponses.Family h r p (num 0) k t ∧
      ExtendibleTables.Extendible (AtomicResponses.Family h r p (num 0)) k t ∧
      Responds h r p (num 0) k t (num 1) truth (num 0) ∧
      Responds h r p (num 0) k t (num 2) parentBody (num 0) ∧
      ¬ Responds h r p (num 0) k t (num 2) targetBody (num 0) := by
  obtain ⟨p,records,masks⟩ := source h
  obtain ⟨r,rank⟩ := KeyDegree.total (parent (M := M))
  let k := S (pair (targetBody (M := M)) (num 0))
  obtain ⟨t,trace⟩ := traceExists k
  have stable := trace.stable records rank masks
  have basic := AtomicResponses.toResponse stable
  have parentHit : mark p (parent (M := M)) (num 0) :=
    (records _ _).mpr ⟨rfl,rfl⟩
  have typed : Assignment.Admissible (names h) (num 0) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  refine ⟨p,r,k,t,rank,records,masks,trace.family records rank masks,
    stable,raisedResponds h r p k t,
    ResponsePrefixes.parentResponds parentHit rank typed,?_⟩
  intro response
  have body := ResponsePrefixes.EventuallyTrue.atPrefix basic
    (response (num 1) (num 0) (Assignment.defaultDomain h) (nextNil (num 2)))
    (lt_succ_self (pair (targetBody (M := M)) (num 0)))
  exact falseBody trace (lt_succ_self _) body


theorem activatedClause :
    FiniteCut.Clause (parent (M := M)) (atom 3 raised target) := by
  have different : (num 2 : M) ≠ num 0 := by
    intro same
    have bad : (2 : Nat) = 0 := num_inj.mp same
    cases bad
  exact .inr (.inl ⟨num 2,raised,targetBody,rfl,rfl,raisedWF,targetBodyWF,
    RawTree.absentAllIntro (num 1) (RawTree.absentEqIntro different different)⟩)

/-- The obstruction just exhibited is genuinely cross-degree. -/
theorem targetAbove {u v : M}
    (first : Degree (raised (M := M)) u)
    (second : Degree (target (M := M)) v) : lt u v := by
  obtain ⟨b,body⟩ := KeyDegree.total (targetBody (M := M))
  obtain ⟨left,right,_,child,_,lower⟩ := KeyDegree.implication body
  have same : right = u := KeyDegree.unique child first
  exact lt_trans (same ▸ lower) (KeyDegree.forallBody targetBodyWF second body)

#print axioms actualBoundary
#print axioms activatedClause
#print axioms targetAbove
end LTF.RULES.RankTail.ActivationFailure
