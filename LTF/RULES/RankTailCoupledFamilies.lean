import LTF.RULES.RankTailImageReading
import LTF.RULES.RankTailOwnResponses

/-! Actual projections of pairs of finite tables. A modified history
is retained in the existential witness. Low-degree response transfer
goes to this real projection family, not to every original table. -/
namespace LTF.RULES.RankTail.CoupledTables
open LTF.A.Model LTF.H6
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → M → Prop} {F : M → M → Prop}
variable {h q k old requested cut input output c e : M}

def Closed (R : M → M → M → Prop) :=
  ∀ {small large input output}, le small large →
    R large input output → R small input output

def Image (R : M → M → M → Prop) (cut output : M) :=
  ∃ input, R cut input output

def Projection (R : M → M → M → Prop) (k old cut input : M) :=
  ∃ output, R cut input output ∧ ExtendibleTables.Prefix k old output

theorem imageDefined (defined : Definable₃ R) :
    Definable₂ (Image R) := by
  unfold Definable₂ Image
  apply dp_ex
  exact app₃ defined (dt_var 1) (dt_var 0) (dt_var 2)

theorem projectionDefined (defined : Definable₃ R) (k old : M) :
    Definable₂ (Projection R k old) := by
  unfold Definable₂ Projection
  apply dp_ex
  exact dp_and (app₃ defined (dt_var 1) (dt_var 2) (dt_var 0))
    (app₂ (ExtendibleTables.prefixDefined k) (dt_const old) (dt_var 0))

theorem imageClosed (closed : Closed R) : ExtendibleTables.Closed (Image R) := by
  intro small large output room source
  obtain ⟨input,paired⟩ := source
  exact ⟨input,closed room paired⟩

theorem projectionClosed (closed : Closed R) :
    ExtendibleTables.Closed (Projection R k old) := by
  intro small large input room source
  obtain ⟨output,paired,history⟩ := source
  exact ⟨output,closed room paired,history⟩

/-- A stable modified prefix supplies an actual original projection
at every internal cutoff. Different witnesses may be used at different
cutoffs; no single finite original table is extended by fiat. -/
theorem projectionInhabited (closed : Closed R)
    (stable : ExtendibleTables.Extendible (Image R) k old)
    (cut : M) : ∃ input, Projection R k old cut input := by
  obtain ⟨output,⟨input,paired⟩,history⟩ :=
    stable (add k cut) (le_add_right k cut)
  exact ⟨input,output,closed (le_add_left k cut) paired,history⟩

theorem lift (defined : Definable₃ R) (closed : Closed R)
    (stable : ExtendibleTables.Extendible (Image R) k old)
    (requested : M) :
    ∃ cut input output, le requested cut ∧ le k cut ∧
      R cut input output ∧ ExtendibleTables.Prefix k old output ∧
      ExtendibleTables.Extendible (Projection R k old) cut input := by
  let cut := add requested k
  obtain ⟨input,⟨output,paired,history⟩,continued⟩ :=
    ExtendibleTables.complete (projectionDefined defined k old)
      (projectionClosed (R := R) (k := k) (old := old) closed)
      (projectionInhabited closed stable) cut
  exact ⟨cut,input,output,le_add_right requested k,le_add_left requested k,
    paired,history,continued⟩

theorem Projection.original
    (source : Projection R k old cut input)
    (actual : ∀ cut input output, R cut input output → F cut input) :
    F cut input := by
  obtain ⟨output,paired,_⟩ := source
  exact actual cut input output paired

theorem originalStable
    (source : ExtendibleTables.Extendible (Projection R k old) cut input)
    (actual : ∀ cut input output, R cut input output → F cut input) :
    ExtendibleTables.Extendible F cut input :=
  source.map (fun _ _ member => Projection.original member actual)

/-- The hypothesis is pointwise and finite at each actual cutoff.
It covers whole Boolean hulls, including distribution consequents. -/
def LowerAgreement (h q : M) (R : M → M → M → Prop) :=
  ∀ cut input output, R cut input output →
    ∀ c e, RankBoolean.Hull q c → Assignment.Admissible (names h) e →
      lt (pair c e) cut → (mark input c e ↔ mark output c e)

theorem eventualTransfer (agree : LowerAgreement h q R)
    (member : RankBoolean.Hull q c)
    (typed : Assignment.Admissible (names h) e)
    (response : RelativeResponses.EventuallyTrue (Image R) k old c e)
    (historyCut history : M) :
    RelativeResponses.EventuallyTrue (Projection R k old)
      historyCut history c e := by
  obtain ⟨bound,ready⟩ := response
  let threshold := S (add bound (pair c e))
  refine ⟨threshold,?_⟩
  intro cut input large source _
  obtain ⟨output,paired,matching⟩ := source
  have later : le bound cut :=
    le_trans (le_trans (le_add_right bound (pair c e))
      (.inl (lt_succ_self _))) large
  have point : lt (pair c e) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_left bound (pair c e)) (lt_succ_self _)) large
  exact (agree cut input output paired c e member typed point).mpr
    (ready cut output later ⟨input,paired⟩ matching)

theorem responseTransfer {i body env : M}
    (agree : LowerAgreement h q R)
    (member : RankBoolean.Hull q body)
    (typed : Assignment.Admissible (names h) env)
    (response : RelativeResponses.Responds (Image R) h k old i body env)
    (historyCut history : M) :
    RelativeResponses.Responds (Projection R k old)
      h historyCut history i body env := by
  intro value updated domain next
  exact eventualTransfer agree member (Assignment.preserves typed domain next.1)
    (response value updated domain next) historyCut history

/-- The genuine projected history and its response are chosen together.
The result is not a response of the whole original family. -/
theorem liftResponse {i body env : M}
    (defined : Definable₃ R) (closed : Closed R)
    (stable : ExtendibleTables.Extendible (Image R) k old)
    (agree : LowerAgreement h q R)
    (member : RankBoolean.Hull q body)
    (typed : Assignment.Admissible (names h) env)
    (response : RelativeResponses.Responds (Image R) h k old i body env)
    (requested : M) :
    ∃ cut input output, le requested cut ∧ le k cut ∧
      R cut input output ∧ ExtendibleTables.Prefix k old output ∧
      ExtendibleTables.Extendible (Projection R k old) cut input ∧
      RelativeResponses.Responds (Projection R k old) h cut input i body env := by
  obtain ⟨cut,input,output,after,above,paired,history,continued⟩ :=
    lift defined closed stable requested
  exact ⟨cut,input,output,after,above,paired,history,continued,
    responseTransfer agree member typed response cut input⟩

theorem responseBelow {i body env degree : M}
    (agree : LowerAgreement h q R)
    (wf : WF body) (rank : Degree (Diagonal.atom 4 i body) degree)
    (within : le degree q)
    (typed : Assignment.Admissible (names h) env)
    (response : RelativeResponses.Responds (Image R) h k old i body env)
    (historyCut history : M) :
    RelativeResponses.Responds (Projection R k old)
      h historyCut history i body env := by
  obtain ⟨bodyDegree,bodyRank⟩ := KeyDegree.total body
  have member : RankBoolean.Hull degree body :=
    RankBoolean.base ⟨wf,bodyDegree,bodyRank,
      KeyDegree.forallBody wf rank bodyRank⟩
  exact responseTransfer agree (RankBoolean.mono member within)
    typed response historyCut history

/-- All actual own tails of a low-degree key move to the same
original table. There is no independent table choice for each clause
or each key in a finite batch. -/
theorem ownTransfer {root rootEnv degree key requested : M}
    (agree : LowerAgreement h q R)
    (paired : R cut input output)
    (formed : WF root) (rank : Degree root degree) (within : le degree q)
    (origin : Key.Graph (num 0) rootEnv root key)
    (box : le (pair requested requested) cut)
    (own : OwnResponses.OwnReady h requested key output) :
    OwnResponses.OwnReady h requested key input := by
  intro head tail env headSmall tailSmall envSmall law typed alias
  obtain ⟨other,otherRank⟩ := KeyDegree.total head
  have equal := Key.measureCoincide formed origin alias rank otherRank
  have aliasRank : Degree head degree := by
    rwa [← equal] at otherRank
  have member : RankBoolean.Hull q tail :=
    RankBoolean.mono (law.lower aliasRank) within
  have point : lt (pair tail env) cut :=
    lt_of_lt_of_le (pair_lt_pair tailSmall envSmall) box
  exact (agree cut input output paired tail env member typed point).mpr
    (own head tail env headSmall tailSmall envSmall law typed alias)

#print axioms lift
#print axioms originalStable
#print axioms eventualTransfer
#print axioms liftResponse
#print axioms responseBelow
#print axioms ownTransfer
end LTF.RULES.RankTail.CoupledTables
