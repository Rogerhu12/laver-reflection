import LTF.RULES.RankTailTruncatedTable
import LTF.RULES.RankTailProtectedCounter

/-! Actual binder rows consume only lower-major validity at their
concrete body query. Strict truncation constructs the full raw-cutoff
table required by TailForces. A protected higher-source counter is
therefore contradictory once those lower-major rows and the exact
strict-slice signs are available at that query. -/
namespace LTF.RULES.RankTail.RowRead
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
open RankSlice (Slice)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {Q : Prop}
variable {h b p s u v r c e f i a x : M}

def Signs (P : M → Prop) (p s e cut : M) :=
  ∀ c, lt c cut →
    (mark p c e → Truncate.Read P c e) ∧
    (mark s c e → ¬ Truncate.Read P c e)

/-- The full checked table is constructed here. The caller supplies
only rows with universal major degree below r, at the actual body
cutoff, and the signs of the two exact strict slices. -/
theorem readTail (predicate : Definable P)
    (left : Slice p r u) (right : Slice s r v)
    (atomic : Truncate.AtomicAt P e)
    (instances : Truncate.LowInstances P e r (S c))
    (distributions : Truncate.LowDistribution P e r (S c))
    (own : Truncate.LowSelf P e r (S c))
    (signs : Signs P u v e (S c))
    (member : RankBoolean.Hull r c)
    (forced : TailForces p s r c e Q) : Truncate.Read P c e ↔ Q := by
  obtain ⟨t,table,_,reads⟩ := Truncate.complete predicate atomic
    instances distributions own (RankPersistent.closed left right) signs
  exact (reads c (lt_succ_self c) member).symm.trans
    ((forced.onSlice left right) t table)

/-- Read one actual positive row at the supplied least update. No
new witness or source support is selected by the completion step. -/
theorem positive (source : Mask h b p s)
    (marked : mark p (atom 4 i a) e) (degree : Degree (atom 4 i a) r)
    (allowed : lt x b ∨ chart selector i a e x) (domain : names h x)
    (next : Next e i x f)
    (left : Slice p r u) (right : Slice s r v)
    (predicate : Definable P) (atomic : Truncate.AtomicAt P f)
    (instances : Truncate.LowInstances P f r (S a))
    (distributions : Truncate.LowDistribution P f r (S a))
    (own : Truncate.LowSelf P f r (S a))
    (signs : Signs P u v f (S a)) : Truncate.Read P a f := by
  have row := source (atom 4 i a) e (.inl marked)
  have formed := NormImages.wfAll row.1
  obtain ⟨g,chosen,forced⟩ :=
    (row.2.2.2 i a r rfl degree).1 marked x allowed domain
  have same : g = f := Choice.nextUnique chosen next
  subst g
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total a
  have member : RankSlice.Family r a :=
    ⟨formed,bodyDegree,bodyRank,KeyDegree.forallBody formed degree bodyRank⟩
  exact (readTail predicate left right atomic instances distributions own signs
    (RankBoolean.base member) forced).mpr trivial

/-- The negative row chooses its real selector witness first. For
that fixed query, lower-major validity and its exact slice signs
suffice to read the body false in any proposed Boolean candidate. -/
theorem negative (source : Mask h b p s)
    (marked : mark s (atom 4 i a) e) (degree : Degree (atom 4 i a) r)
    (left : Slice p r u) (right : Slice s r v) :
    ∃ x, names h x ∧ chart selector i a e x ∧
      ∃ f, Next e i x f ∧
        ∀ (P : M → Prop), Definable P →
          Truncate.AtomicAt P f →
          Truncate.LowInstances P f r (S a) →
          Truncate.LowDistribution P f r (S a) →
          Truncate.LowSelf P f r (S a) →
          Signs P u v f (S a) → ¬ Truncate.Read P a f := by
  have row := source (atom 4 i a) e (.inr marked)
  have formed := NormImages.wfAll row.1
  obtain ⟨x,domain,selected,f,next,forced⟩ :=
    (row.2.2.2 i a r rfl degree).2 marked
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total a
  have member : RankSlice.Family r a :=
    ⟨formed,bodyDegree,bodyRank,KeyDegree.forallBody formed degree bodyRank⟩
  refine ⟨x,domain,selected,f,next,?_⟩
  intro P predicate atomic instances distributions own signs yes
  exact (readTail predicate left right atomic instances distributions own signs
    (RankBoolean.base member) forced).mp yes

/-- The higher counter's source marker belongs to this actual Mask.
Its least update is allowed by the already uniform witness budget.
Only logical rows below that source head's own degree are used; the
new reading is not assumed to satisfy all checked rows. -/
theorem higherConflict
    {r chosen bound witnessBound x a aliasEnv y target challenge : M}
    (query : Patch.Protected.HigherCounter P h p r chosen
      bound witnessBound x a aliasEnv y target)
    (predicate : Definable P) (source : Mask h challenge p s)
    (large : le witnessBound challenge)
    (left : Slice p query.sourceRank u) (right : Slice s query.sourceRank v)
    (atomic : Truncate.AtomicAt
      (Patch.Protected.Terminal P h p r chosen) query.query.updated)
    (instances : Truncate.LowInstances
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (distributions : Truncate.LowDistribution
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (own : Truncate.LowSelf
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (signs : Signs (Patch.Protected.Terminal P h p r chosen)
      u v query.query.updated (S query.body)) : False := by
  have allowed : lt query.query.value challenge ∨
      chart selector x query.body query.sourceEnv query.query.value :=
    .inl (lt_of_lt_of_le query.query.valueSmall large)
  have actual := positive source query.marked query.degree
    allowed query.query.domain query.query.next left right
    (Patch.Protected.terminalDefined predicate h p r chosen)
    atomic instances distributions own signs
  exact query.query.falseBody actual

/-- The budget depends on the fixed seed p, while the actual row
may live in a later extension. Its response is read using the exact
strict slices of that extension; their signs are explicit inputs. -/
theorem higherConflictExtension
    {r chosen bound witnessBound x a aliasEnv y target challenge seedNo actualP actualS : M}
    (query : Patch.Protected.HigherCounter P h p r chosen
      bound witnessBound x a aliasEnv y target)
    (predicate : Definable P) (source : Mask h challenge actualP actualS)
    (keep : Free.Includes p seedNo actualP actualS)
    (large : le witnessBound challenge)
    (left : Slice actualP query.sourceRank u)
    (right : Slice actualS query.sourceRank v)
    (atomic : Truncate.AtomicAt
      (Patch.Protected.Terminal P h p r chosen) query.query.updated)
    (instances : Truncate.LowInstances
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (distributions : Truncate.LowDistribution
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (own : Truncate.LowSelf
      (Patch.Protected.Terminal P h p r chosen) query.query.updated
      query.sourceRank (S query.body))
    (signs : Signs (Patch.Protected.Terminal P h p r chosen)
      u v query.query.updated (S query.body)) : False := by
  have allowed : lt query.query.value challenge ∨
      chart selector x query.body query.sourceEnv query.query.value :=
    .inl (lt_of_lt_of_le query.query.valueSmall large)
  have actual := positive source (keep.1 _ _ query.marked) query.degree
    allowed query.query.domain query.query.next left right
    (Patch.Protected.terminalDefined predicate h p r chosen)
    atomic instances distributions own signs
  exact query.query.falseBody actual

#print axioms higherConflictExtension
#print axioms readTail
#print axioms positive
#print axioms negative
#print axioms higherConflict
end LTF.RULES.RankTail.RowRead
