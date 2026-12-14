import LTF.RULES.RankTailObservationPatch
import LTF.RULES.RankTailVisibleAlias

/-! A visible protected distribution head has a genuinely visible
right universal child. Its new failure is an actual antecedent
change; it is not an arbitrary unrelated false target. -/
namespace LTF.RULES.RankTail.ObservationPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h nodes priority degree chosen i a b e majorKey majorDegree : M}

theorem targetVisible
    (major : Key.Graph (num 0) e (atom 4 i (atom 3 a b)) majorKey)
    (visible : Visible h nodes majorKey) :
    ∃ key, Key.Graph (num 0) e (atom 4 i b) key ∧ Visible h nodes key := by
  obtain ⟨body,env,wf,typed,point,origin⟩ :=
    VisibleAlias.universal major visible
  obtain ⟨left,right,key,shape,first,second⟩ := Conditional.rightHead origin major
  have children : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ wf)
  have below : lt right body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have smaller := MultiArchiveMax.pointSmall
    (.inl (Conditional.headSmall i below)) point
  exact ⟨key,second,atom 4 i right,env,RawTree.wfAllIntro i children.2,
    typed,smaller,first⟩

theorem headKept {body env key rank : M}
    (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wf : WF body)
    (graph : Key.Graph (num 0) env (atom 4 i body) key)
    (atRank : Degree (atom 4 i body) rank) (within : le rank priority)
    (visible : Visible h nodes key) :
    Truncate.Read (Terminal P h nodes priority degree chosen) (atom 4 i body) env ↔
      Truncate.Read P (atom 4 i body) env := by
  rw [head predicate wf graph atRank]
  constructor
  · rintro (⟨before,_⟩ | same)
    · exact before
    · exact (invisible (same ▸ visible)).elim
  · intro before
    exact .inl ⟨before,.inl
      ⟨visible,(Patch.lowAt (RawTree.wfAllIntro i wf) graph atRank).mpr within⟩⟩

/-- The target is already a visible lower priority. Its false value
is unchanged, while the actual fresh antecedent becomes newly true.
Freshness is not needed for this Boolean classification itself. -/
theorem distributionFlip
    (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (wa : WF a) (wb : WF b)
    (major : Key.Graph (num 0) e (atom 4 i (atom 3 a b)) majorKey)
    (atRank : Degree (atom 4 i (atom 3 a b)) majorDegree)
    (within : le majorDegree priority)
    (visible : Visible h nodes majorKey)
    (before : Truncate.Read P (atom 3 a (atom 4 i b)) e)
    (after : ¬ Truncate.Read (Terminal P h nodes priority degree chosen)
      (atom 3 a (atom 4 i b)) e) :
    ∃ key rank, Key.Graph (num 0) e (atom 4 i b) key ∧
      Visible h nodes key ∧ Degree (atom 4 i b) rank ∧
      lt rank majorDegree ∧ le rank priority ∧
      ¬ Truncate.Read P a e ∧
      Truncate.Read (Terminal P h nodes priority degree chosen) a e ∧
      ¬ Truncate.Read P (atom 4 i b) e ∧
      ¬ Truncate.Read (Terminal P h nodes priority degree chosen) (atom 4 i b) e := by
  let New := Terminal P h nodes priority degree chosen
  have newDP : Definable New := terminalDefined predicate h nodes priority degree chosen
  have bad : ¬ (Truncate.Read New a e → Truncate.Read New (atom 4 i b) e) :=
    fun yes => after ((Truncate.implication newDP a (atom 4 i b) e).mpr yes)
  have condition : Truncate.Read New a e := by
    apply Classical.byContradiction
    intro no
    exact bad (fun yes => (no yes).elim)
  have denied : ¬ Truncate.Read New (atom 4 i b) e :=
    fun yes => bad (fun _ => yes)
  obtain ⟨key,origin,targetVisible⟩ := targetVisible major visible
  obtain ⟨rank,targetRank⟩ := KeyDegree.total (atom 4 i b)
  have lower := DistRank.targetBelow atRank targetRank
  have bounded : le rank priority := le_trans (.inl lower) within
  have unchanged := headKept (degree := degree) predicate invisible wb origin targetRank bounded targetVisible
  have oldFalse : ¬ Truncate.Read P (atom 4 i b) e :=
    fun yes => denied (unchanged.mpr yes)
  have oldCondition : ¬ Truncate.Read P a e :=
    fun yes => oldFalse ((Truncate.implication predicate a (atom 4 i b) e).mp before yes)
  exact ⟨key,rank,origin,targetVisible,targetRank,lower,bounded,
    oldCondition,condition,oldFalse,denied⟩

#print axioms targetVisible
#print axioms headKept
#print axioms distributionFlip
end LTF.RULES.RankTail.ObservationPatch
