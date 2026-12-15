import LTF.RULES.RankTailRowRead
import LTF.RULES.RawRec
import LTF.RULES.RankTailFiniteCut
import LTF.RULES.MultiArchiveMax

/-! A genuine binder response can fail in a proposed key reading
only at an actual source assertion or an actual lower-major logical
row. No prior validity of those lower rows is assumed. The least
logical obstruction is selected by PA leastness in the same reading,
assignment, and raw cutoff. -/
namespace LTF.RULES.RankTail.LocalObstruction
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {Q : Prop}
variable {h b p s u v r c e f i a x cut q : M}

/-- The major and tail retain their actual raw certificates.
All three alternatives are queried at this one assignment and cutoff. -/
def LogicalFault (P : M → Prop) (e cut q : M) :=
  (∃ x y a d, lt (KeyTruth.instCode x a d) cut ∧
    WF a ∧ Safe x y a ∧ Subst x y a d ∧ Degree (atom 4 x a) q ∧
    Truncate.Read P (atom 4 x a) e ∧ ¬ Truncate.Read P d e) ∨
  (∃ i a b, lt (DistGeneral.code i a b) cut ∧
    WF a ∧ WF b ∧ Absent i a ∧ Degree (atom 4 i (atom 3 a b)) q ∧
    Truncate.Read P (atom 4 i (atom 3 a b)) e ∧
    Truncate.Read P a e ∧ ¬ Truncate.Read P (atom 4 i b) e) ∨
  (∃ i a, lt (atom 4 i a) cut ∧ WF a ∧ Degree (atom 4 i a) q ∧
    Truncate.Read P (atom 4 i a) e ∧ ¬ Truncate.Read P a e)

def SignFault (P : M → Prop) (p s r e cut : M) :=
  ∃ c, lt c cut ∧ RankSlice.Family r c ∧
    ((mark p c e ∧ ¬ Truncate.Read P c e) ∨
      (mark s c e ∧ Truncate.Read P c e))

private theorem safeDP {n : Nat}
    {x y a : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) :
    DP (fun ρ => Safe (x ρ) (y ρ) (a ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.safe)
    (dt_pair dx (dt_pair dy da)) (dt_const (num 1))

private theorem substDP {n : Nat}
    {x y a d : (Fin n → M) → M}
    (dx : DT x) (dy : DT y) (da : DT a) (dd : DT d) :
    DP (fun ρ => Subst (x ρ) (y ρ) (a ρ) (d ρ)) :=
  app₂ (RawRec.runDef (M := M) B.Raw.subst)
    (dt_pair dx (dt_pair dy da)) dd

private theorem absentDP {n : Nat}
    {x a : (Fin n → M) → M}
    (dx : DT x) (da : DT a) :
    DP (fun ρ => Absent (x ρ) (a ρ)) := by
  unfold Absent
  exact app₂ (RawRec.runDef (M := M) B.Raw.free)
    (dt_pair dx da) (dt_const (num 0))

theorem logicalFaultDefined (predicate : Definable P) (e cut : M) :
    Definable (LogicalFault P e cut) := by
  unfold Definable LogicalFault
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold KeyTruth.instCode atom
      apply dp_lt <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · exact app₁ NormImages.wfDefined (dt_var _)
    apply dp_and
    · exact safeDP (dt_var _) (dt_var _) (dt_var _)
    apply dp_and
    · exact substDP (dt_var _) (dt_var _) (dt_var _) (dt_var _)
    apply dp_and
    · apply app₂ KeyDegree.defined
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_var
    apply dp_and
    · apply app₂ (Truncate.defined predicate)
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
    · exact dp_not (app₂ (Truncate.defined predicate) (dt_var _) (dt_const e))
  apply dp_or
  · apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold DistGeneral.code atom
      apply dp_lt <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · exact app₁ NormImages.wfDefined (dt_var _)
    apply dp_and
    · exact app₁ NormImages.wfDefined (dt_var _)
    apply dp_and
    · exact absentDP (dt_var _) (dt_var _)
    apply dp_and
    · apply app₂ KeyDegree.defined
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_var
    apply dp_and
    · apply app₂ (Truncate.defined predicate)
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
    apply dp_and
    · exact app₂ (Truncate.defined predicate) (dt_var _) (dt_const e)
    · apply dp_not
      apply app₂ (Truncate.defined predicate)
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
  · apply dp_ex
    apply dp_ex
    apply dp_and
    · unfold atom
      apply dp_lt <;> repeat' first | apply dt_pair | apply dt_var | apply dt_const
    apply dp_and
    · exact app₁ NormImages.wfDefined (dt_var _)
    apply dp_and
    · apply app₂ KeyDegree.defined
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_var
    apply dp_and
    · apply app₂ (Truncate.defined predicate)
      · unfold atom
        repeat' first | apply dt_pair | apply dt_var | apply dt_const
      · apply dt_const
    · exact dp_not (app₂ (Truncate.defined predicate) (dt_var _) (dt_const e))


/-- Each logical obstruction has one actual Clause, with both its
head and full tail below the original raw query cutoff. -/
theorem LogicalFault.clause (fault : LogicalFault P e cut q)
    (predicate : Definable P) :
    ∃ head tail row, FiniteCut.Clause head tail ∧ Degree head q ∧
      lt row cut ∧ le head row ∧ le tail row ∧
      Truncate.Read P head e ∧ ¬ Truncate.Read P tail e ∧
      RankBoolean.Hull q tail := by
  rcases fault with ⟨x,y,a,d,small,wf,safe,sub,rank,yes,no⟩ |
    ⟨i,a,b,small,wa,wb,fresh,rank,yes,condition,no⟩ |
    ⟨i,a,small,wf,rank,yes,no⟩
  · have law : FiniteCut.Clause (atom 4 x a) d :=
      .inl ⟨x,y,a,rfl,wf,safe,sub⟩
    exact ⟨atom 4 x a,d,KeyTruth.instCode x a d,law,rank,small,
      .inl (Choice.leftSmall 3 (atom 4 x a) d),
      .inl (Choice.rightSmall 3 (atom 4 x a) d),yes,no,law.lower rank⟩
  · have law : FiniteCut.Clause (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) :=
      .inr (.inl ⟨i,a,b,rfl,rfl,wa,wb,fresh⟩)
    have denied : ¬ Truncate.Read P (atom 3 a (atom 4 i b)) e :=
      fun truth => no ((Truncate.implication predicate a (atom 4 i b) e).mp truth condition)
    exact ⟨atom 4 i (atom 3 a b),atom 3 a (atom 4 i b),DistGeneral.code i a b,
      law,rank,small,
      .inl (Choice.leftSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))),
      .inl (Choice.rightSmall 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))),
      yes,denied,law.lower rank⟩
  · have law : FiniteCut.Clause (atom 4 i a) a :=
      .inr (.inr ⟨i,a,rfl,rfl,wf⟩)
    exact ⟨atom 4 i a,a,atom 4 i a,law,rank,small,
      le_refl _,.inl (Choice.rightSmall 4 i a),yes,no,law.lower rank⟩

/-- A finite bound on the one body query bounds the returned actual
head and tail points. The later Mask's numerical code is not used. -/
theorem LogicalFault.queryPoints {body pointBound : M}
    (fault : LogicalFault P e (S body) q)
    (predicate : Definable P) (query : lt (pair body e) pointBound) :
    ∃ head tail, FiniteCut.Clause head tail ∧ Degree head q ∧
      lt (pair head e) pointBound ∧ lt (pair tail e) pointBound ∧
      Truncate.Read P head e ∧ ¬ Truncate.Read P tail e ∧
      RankBoolean.Hull q tail := by
  obtain ⟨head,tail,row,law,rank,small,left,right,yes,no,lower⟩ :=
    fault.clause predicate
  have rowSmall : le row body := lt_succ.mp small
  exact ⟨head,tail,law,rank,
    MultiArchiveMax.pointSmall (le_trans left rowSmall) query,
    MultiArchiveMax.pointSmall (le_trans right rowSmall) query,yes,no,lower⟩

/-- Excluding concrete failed rows recovers precisely the three
lower-major fields required by the actual completion theorem. -/
theorem rowsOfNoFault (predicate : Definable P)
    (none : ∀ q, lt q r → ¬ LogicalFault P e cut q) :
    Truncate.LowInstances P e r cut ∧
      Truncate.LowDistribution P e r cut ∧ Truncate.LowSelf P e r cut := by
  refine ⟨?_,?_,?_⟩
  · intro x y a d q small wf safe sub rank lower
    apply (Truncate.implication predicate (atom 4 x a) d e).mpr
    intro head
    apply Classical.byContradiction
    intro denied
    exact none q lower (.inl ⟨x,y,a,d,small,wf,safe,sub,rank,head,denied⟩)
  · intro i a b q wa wb absent small rank lower
    apply (Truncate.implication predicate
      (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
    intro head
    apply (Truncate.implication predicate a (atom 4 i b) e).mpr
    intro condition
    apply Classical.byContradiction
    intro denied
    exact none q lower
      (.inr (.inl ⟨i,a,b,small,wa,wb,absent,rank,head,condition,denied⟩))
  · intro i a q wf small rank lower head
    apply Classical.byContradiction
    intro denied
    exact none q lower (.inr (.inr ⟨i,a,small,wf,rank,head,denied⟩))

structure LeastFault (P : M → Prop) (e cut r : M) where
  degree : M
  below : lt degree r
  failed : LogicalFault P e cut degree
  least : ∀ q, lt q degree → ¬ LogicalFault P e cut q

/-- Leastness is internal, with a definable predicate and an actual
failed row as its witness. It is not induction over an external tree. -/
theorem choose (predicate : Definable P)
    (witness : ∃ q, lt q r ∧ LogicalFault P e cut q) :
    Nonempty (LeastFault P e cut r) := by
  obtain ⟨q,lower,failed⟩ := witness
  obtain ⟨degree,bad,least⟩ :=
    Names.least (logicalFaultDefined predicate e cut) q failed
  have inside : le degree q :=
    le_of_not_lt (fun high => least q high failed)
  exact ⟨⟨degree,lt_of_le_of_lt inside lower,bad,least⟩⟩

theorem LeastFault.lowerRows (fault : LeastFault P e cut r)
    (predicate : Definable P) :
    Truncate.LowInstances P e fault.degree cut ∧
      Truncate.LowDistribution P e fault.degree cut ∧
      Truncate.LowSelf P e fault.degree cut :=
  rowsOfNoFault predicate fault.least

/-- The strict source slice is formed here. If every displayed
source sign and lower row were correct, strict truncation would
construct the checked table that contradicts the given real force. -/
theorem tailExit (predicate : Definable P)
    (atomic : Truncate.AtomicAt P e)
    (member : RankBoolean.Hull r c)
    (forced : TailForces p s r c e Q)
    (failed : ¬ (Truncate.Read P c e ↔ Q)) :
    SignFault P p s r e (S c) ∨ Nonempty (LeastFault P e (S c) r) := by
  by_cases lost : SignFault P p s r e (S c)
  · exact .inl lost
  apply Or.inr
  apply choose predicate
  apply Classical.byContradiction
  intro absent
  have none : ∀ q, lt q r → ¬ LogicalFault P e (S c) q :=
    fun q lower bad => absent ⟨q,lower,bad⟩
  have rows := rowsOfNoFault predicate none
  obtain ⟨u,left⟩ := RankSlice.clip p r
  obtain ⟨v,right⟩ := RankSlice.clip s r
  have signs : RowRead.Signs P u v e (S c) := by
    intro d small
    constructor
    · intro hit
      apply Classical.byContradiction
      intro denied
      exact lost ⟨d,small,left.member hit,.inl ⟨left.forget hit,denied⟩⟩
    · intro hit yes
      exact lost ⟨d,small,right.member hit,.inr ⟨right.forget hit,yes⟩⟩
  exact failed (RowRead.readTail predicate left right atomic
    rows.1 rows.2.1 rows.2.2 signs member forced)

/-- The same actual least update supplies the response and the
local obstruction. No new query assignment is selected. -/
theorem positiveExit (source : Mask h b p s)
    (marked : mark p (atom 4 i a) e) (rank : Degree (atom 4 i a) r)
    (allowed : lt x b ∨ chart selector i a e x) (domain : names h x)
    (next : Next e i x f)
    (predicate : Definable P) (atomic : Truncate.AtomicAt P f)
    (failed : ¬ Truncate.Read P a f) :
    SignFault P p s r f (S a) ∨ Nonempty (LeastFault P f (S a) r) := by
  have row := source (atom 4 i a) e (.inl marked)
  have wf := NormImages.wfAll row.1
  obtain ⟨actual,step,forced⟩ :=
    (row.2.2.2 i a r rfl rank).1 marked x allowed domain
  have same : actual = f := Choice.nextUnique step next
  subst actual
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total a
  have member : RankBoolean.Hull r a :=
    RankBoolean.base ⟨wf,bodyDegree,bodyRank,KeyDegree.forallBody wf rank bodyRank⟩
  exact tailExit predicate atomic member forced
    (fun reading => failed (reading.mpr trivial))

/-- Only a genuine negative marker chooses a selector witness.
For any proposed reading true at that actual body, the same local
source-or-row alternatives are obtained. -/
theorem negativeExit (source : Mask h b p s)
    (marked : mark s (atom 4 i a) e) (rank : Degree (atom 4 i a) r) :
    ∃ x, names h x ∧ chart selector i a e x ∧
      ∃ f, Next e i x f ∧
        ∀ (P : M → Prop), Definable P → Truncate.AtomicAt P f →
          Truncate.Read P a f →
          SignFault P p s r f (S a) ∨ Nonempty (LeastFault P f (S a) r) := by
  have row := source (atom 4 i a) e (.inr marked)
  have wf := NormImages.wfAll row.1
  obtain ⟨x,domain,selected,f,next,forced⟩ :=
    (row.2.2.2 i a r rfl rank).2 marked
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total a
  have member : RankBoolean.Hull r a :=
    RankBoolean.base ⟨wf,bodyDegree,bodyRank,KeyDegree.forallBody wf rank bodyRank⟩
  refine ⟨x,domain,selected,f,next,?_⟩
  intro P predicate atomic yes
  exact tailExit predicate atomic member forced (fun reading => reading.mp yes)

/-- Even before proving the three lower row families, a real
protected instance counter gives an actual strictly smaller failure.
The first alternative refers to this actual extension's signs. -/
theorem higherExit
    {raised chosen bound witnessBound binder body aliasEnv name target challenge seedNo actualP actualS : M}
    (query : Patch.Protected.HigherCounter P h p raised chosen
      bound witnessBound binder body aliasEnv name target)
    (predicate : Definable P) (source : Mask h challenge actualP actualS)
    (keep : Free.Includes p seedNo actualP actualS)
    (large : le witnessBound challenge)
    (atomic : Truncate.AtomicAt
      (Patch.Protected.Terminal P h p raised chosen) query.query.updated) :
    SignFault (Patch.Protected.Terminal P h p raised chosen)
        actualP actualS query.sourceRank query.query.updated (S query.body) ∨
      Nonempty (LeastFault (Patch.Protected.Terminal P h p raised chosen)
        query.query.updated (S query.body) query.sourceRank) := by
  have allowed : lt query.query.value challenge ∨
      chart selector binder query.body query.sourceEnv query.query.value :=
    .inl (lt_of_lt_of_le query.query.valueSmall large)
  exact positiveExit source (keep.1 _ _ query.marked) query.degree
    allowed query.query.domain query.query.next
    (Patch.Protected.terminalDefined predicate h p raised chosen)
    atomic query.query.falseBody


/-- Actual old slice signs and the literal negative-key exclusion
suffice to remove the source branch of the protected patch. No
correctness of the new logical rows is used in this argument. -/
theorem protectedNoSignFault
    {raised chosen : M}
    (source : Mask h b p s) (left : Slice p r u) (right : Slice s r v)
    (predicate : Definable P)
    (typed : Assignment.Admissible (names h) e)
    (before : RowRead.Signs P u v e cut)
    (safe : ∀ c, lt c cut → mark s c e → ¬ Key.Graph (num 0) e c chosen) :
    ¬ SignFault (Patch.Protected.Terminal P h p raised chosen) p s r e cut := by
  rintro ⟨c,small,member,positive | negative⟩
  · have hit := positive.1
    have yes := (before c small).1 (left.keeps member hit)
    exact positive.2 (Patch.Protected.positiveKept predicate hit
      (source.formed (.inl hit)) (source.leaf (.inl hit)) typed yes)
  · have hit := negative.1
    have no := (before c small).2 (right.keeps member hit)
    exact safe c small hit
      (Patch.Protected.negativeGain predicate (source.leaf (.inr hit)) no negative.2)

/-- This is the concrete least-row consumer for a protected direct
counter. The three formerly required lower-validity inputs have
disappeared: a strictly lower actual failed row is returned instead. -/
theorem higherLogicalExit
    {raised chosen bound witnessBound binder body aliasEnv name target challenge : M}
    (query : Patch.Protected.HigherCounter P h p raised chosen
      bound witnessBound binder body aliasEnv name target)
    (predicate : Definable P) (source : Mask h challenge p s)
    (large : le witnessBound challenge)
    (left : Slice p query.sourceRank u) (right : Slice s query.sourceRank v)
    (atomic : Truncate.AtomicAt
      (Patch.Protected.Terminal P h p raised chosen) query.query.updated)
    (before : RowRead.Signs P u v query.query.updated (S query.body))
    (safe : ∀ c, lt c (S query.body) → mark s c query.query.updated →
      ¬ Key.Graph (num 0) query.query.updated c chosen) :
    Nonempty (LeastFault (Patch.Protected.Terminal P h p raised chosen)
      query.query.updated (S query.body) query.sourceRank) := by
  have result := higherExit query predicate source
    (show Free.Includes p s p s from
      ⟨fun _ _ hit => hit,fun _ _ hit => hit⟩) large atomic
  exact result.resolve_left
    (protectedNoSignFault source left right predicate
      query.query.admitted before safe)

#print axioms LogicalFault.queryPoints
#print axioms protectedNoSignFault
#print axioms higherLogicalExit
#print axioms logicalFaultDefined
#print axioms choose
#print axioms tailExit
#print axioms positiveExit
#print axioms negativeExit
#print axioms higherExit
end LTF.RULES.RankTail.LocalObstruction
