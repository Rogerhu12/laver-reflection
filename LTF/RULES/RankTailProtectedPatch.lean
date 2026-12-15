import LTF.RULES.RankTailPatch

/-! The critical patch can retain every actual positive source key.
It then preserves all positive source assertions. A newly false raw
instance has either the raised key as its head or the key of a genuine
higher-degree positive source marker. Both cases remain explicit
obligations; neither is assumed impossible. -/
namespace LTF.RULES.RankTail.Patch.Protected
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Safe Subst)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p r c d e f key chosen root rootEnv x y a s : M}

def Sources (h p key : M) :=
  ∃ c e, mark p c e ∧ WF c ∧ Assignment.Admissible (names h) e ∧
    Key.Graph (num 0) e c key

theorem sourcesDefined (h p : M) : Definable (Sources h p) := by
  unfold Definable Sources Assignment.Admissible
  repeat' first
    | apply Assignment.dpLookup
    | apply app₁ NormImages.wfDefined
    | apply app₁ (Tower.defined h)
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

def Terminal (P : M → Prop) (h p r chosen key : M) :=
  (P key ∧ (¬ Patch.Universal key ∨ Patch.Low r key ∨ Sources h p key)) ∨ key = chosen

theorem terminalDefined (predicate : Definable P) (h p r chosen : M) :
    Definable (Terminal P h p r chosen) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ predicate (dt_var 0))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 0)))
        (dp_or (app₂ Patch.lowDefined (dt_const r) (dt_var 0))
          (app₁ (sourcesDefined h p) (dt_var 0)))))
    (dp_eq (dt_var 0) (dt_const chosen))

theorem hullAgreement (first : Definable P) (second : Definable Q)
    (agree : ∀ c key, RankSlice.Family r c → Free.Leaf c →
      Key.Graph (num 0) f c key → (P key ↔ Q key))
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth P key ↔ BooleanValue.Truth Q key := by
  let R := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (BooleanValue.Truth P key ↔ BooleanValue.Truth Q key)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff (app₁ (BooleanValue.truthDef first) (dt_var 0))
      (app₁ (BooleanValue.truthDef second) (dt_var 0))
  suffices R c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      BooleanValue.Truth P key ↔ BooleanValue.Truth Q key :=
    (BooleanValue.truthLeaf first (Key.leaf graph leaf)).trans
      ((agree c key (RankBoolean.leafFamily member leaf) leaf graph).trans
        (BooleanValue.truthLeaf second (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative first q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative second q).symm)
  · obtain ⟨q,t,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication first q t).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) t children.2 right)).trans
        (BooleanValue.truthImplication second q t).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem lowerTruth (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P h p r chosen) key ↔ BooleanValue.Truth P key := by
  apply hullAgreement (terminalDefined predicate h p r chosen) predicate
    (r := r) (f := f) (member := member) (graph := graph)
  intro c key family _ graph
  obtain ⟨wf,s,rank,small⟩ := family
  have low : Patch.Low r key := (Patch.lowAt wf graph rank).mpr (.inl small)
  have different : key ≠ chosen := by
    intro same
    have ranks := Key.measureCoincide formed origin (same ▸ graph) degree rank
    rw [← ranks] at small
    exact lt_irrefl _ small
  constructor
  · rintro (⟨yes,_⟩ | same)
    · exact yes
    · exact (different same).elim
  · exact fun yes => .inl ⟨yes,.inr (.inl low)⟩

theorem lowerRead (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) :
    Patch.Read (Terminal P h p r chosen) c f ↔ Patch.Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (Patch.readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans (Patch.readAt graph).symm)

theorem head (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 x a) key)
    (rank : Degree (atom 4 x a) s) :
    Patch.Read (Terminal P h p r chosen) (atom 4 x a) e ↔
      (Patch.Read P (atom 4 x a) e ∧ (le s r ∨ Sources h p key)) ∨ key = chosen := by
  have leaf : Free.Leaf key := Key.leaf graph ⟨x,a,.inr (.inr rfl)⟩
  have original : Patch.Read P (atom 4 x a) e ↔ P key :=
    (Patch.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have kept : (¬ Patch.Universal key ∨ Patch.Low r key ∨ Sources h p key) ↔
      le s r ∨ Sources h p key := by
    constructor
    · rintro (no | low | source)
      · exact (no (Patch.universalKey graph)).elim
      · exact .inl ((Patch.lowAt (RawTree.wfAllIntro x wf) graph rank).mp low)
      · exact .inr source
    · rintro (low | source)
      · exact .inr (.inl ((Patch.lowAt (RawTree.wfAllIntro x wf) graph rank).mpr low))
      · exact .inr (.inr source)
  exact ((Patch.readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate h p r chosen) leaf)).trans
      (or_congr (and_congr original.symm kept) Iff.rfl)

theorem positiveKept (predicate : Definable P)
    (hit : mark p c e) (wf : WF c) (leaf : Free.Leaf c)
    (admitted : Assignment.Admissible (names h) e) (old : Patch.Read P c e) :
    Patch.Read (Terminal P h p r chosen) c e := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have yes : P key := (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mp
    ((Patch.readAt graph).mp old)
  exact (Patch.readAt graph).mpr
    ((BooleanValue.truthLeaf (terminalDefined predicate h p r chosen)
      (Key.leaf graph leaf)).mpr (.inl ⟨yes,.inr (.inr ⟨c,e,hit,wf,admitted,graph⟩)⟩))

theorem negativeGain (predicate : Definable P)
    (leaf : Free.Leaf c) (old : ¬ Patch.Read P c e)
    (gained : Patch.Read (Terminal P h p r chosen) c e) :
    Key.Graph (num 0) e c chosen := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have yes := (BooleanValue.truthLeaf (terminalDefined predicate h p r chosen)
    (Key.leaf graph leaf)).mp ((Patch.readAt graph).mp gained)
  rcases yes with ⟨previous,_⟩ | same
  · exact (old ((Patch.readAt graph).mpr
      ((BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mpr previous))).elim
  · exact same ▸ graph

/-- The second alternative names a real positive source key. Its
higher rank is proved, and its substituted target was true before the
patch but is false afterwards. -/
theorem instanceFailure (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (old : Patch.Read P (KeyTruth.instCode x a d) e)
    (failed : ¬ Patch.Read (Terminal P h p r chosen) (KeyTruth.instCode x a d) e) :
    (Key.Graph (num 0) e (atom 4 x a) chosen ∧
      RankSlice.Family r d ∧ ¬ Patch.Read P d e) ∨
    (∃ key s, Key.Graph (num 0) e (atom 4 x a) key ∧
      Degree (atom 4 x a) s ∧ lt r s ∧ Sources h p key ∧
      Patch.Read P d e ∧ ¬ Patch.Read (Terminal P h p r chosen) d e) := by
  have before := (Patch.implication predicate (atom 4 x a) d e).mp old
  have bad : ¬ (Patch.Read (Terminal P h p r chosen) (atom 4 x a) e →
      Patch.Read (Terminal P h p r chosen) d e) :=
    fun clause => failed ((Patch.implication (terminalDefined predicate h p r chosen)
      (atom 4 x a) d e).mpr clause)
  have yes : Patch.Read (Terminal P h p r chosen) (atom 4 x a) e := by
    apply Classical.byContradiction
    intro no
    exact bad (fun yes => (no yes).elim)
  have no : ¬ Patch.Read (Terminal P h p r chosen) d e :=
    fun yes => bad (fun _ => yes)
  obtain ⟨key,graph⟩ := Key.total e (atom 4 x a) (num 0)
  obtain ⟨s,rank⟩ := KeyDegree.total (atom 4 x a)
  obtain ⟨t,targetRank⟩ := KeyDegree.total d
  have targetWF := RawTree.substWF wf sub
  have child := KeyDegree.substitutedBelow wf safe sub rank targetRank
  by_cases same : key = chosen
  · have chosenGraph : Key.Graph (num 0) e (atom 4 x a) chosen := same ▸ graph
    have ranks := Key.measureCoincide formed origin chosenGraph degree rank
    have member : RankSlice.Family r d := by
      refine ⟨targetWF,t,targetRank,?_⟩
      rwa [← ranks] at child
    exact .inl ⟨chosenGraph,member,fun previous =>
      no ((lowerRead predicate formed degree origin (RankBoolean.base member)).mpr previous)⟩
  · have positive := ((head predicate wf graph rank).mp yes).resolve_right same
    have large : ¬ le s r := by
      intro small
      have member : RankSlice.Family r d :=
        ⟨targetWF,t,targetRank,lt_of_lt_of_le child small⟩
      exact no ((lowerRead predicate formed degree origin (RankBoolean.base member)).mpr
        (before positive.1))
    have high : lt r s := Classical.byContradiction fun no => large (le_of_not_lt no)
    exact .inr ⟨key,s,graph,rank,high,positive.2.resolve_left large,before positive.1,no⟩

#print axioms sourcesDefined
#print axioms lowerTruth
#print axioms positiveKept
#print axioms negativeGain
#print axioms instanceFailure
end LTF.RULES.RankTail.Patch.Protected
