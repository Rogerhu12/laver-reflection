import LTF.RULES.RankTailBudget
import LTF.RULES.BooleanValue
import LTF.RULES.RankBoolean
import LTF.RULES.KeySubstitution

/-! A concrete critical patch of an arbitrary definable key valuation.
Universal leaves above one source degree are cleared, and one complete
key class at that degree is raised. The resulting Boolean reading is
constructed by finite tables. Its failure modes are proved below; it
is not assumed to preserve all logical laws or all signed supports. -/
namespace LTF.RULES.RankTail.Patch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {r s c d e f key chosen root rootEnv i a x y : M}

def Universal (key : M) := ∃ i a, key = atom 4 (Key.boundKey i) a

def Low (r key : M) :=
  ∃ c e s, WF c ∧ Key.Graph (num 0) e c key ∧ Degree c s ∧ le s r

def Terminal (P : M → Prop) (r chosen key : M) :=
  (P key ∧ (¬ Universal key ∨ Low r key)) ∨ key = chosen

theorem universalDefined : Definable (Universal (M := M)) := by
  unfold Definable Universal atom Key.boundKey
  repeat' first
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_ex

theorem lowDefined : Definable₂ (Low (M := M)) := by
  unfold Definable₂ Low le
  repeat' first
    | apply app₁ NormImages.wfDefined
    | apply app₄ Key.defGraph
    | apply app₂ KeyDegree.defined
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_or
    | apply dp_ex

theorem terminalDefined (defined : Definable P) (r chosen : M) :
    Definable (Terminal P r chosen) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ defined (dt_var 0))
      (dp_or (dp_not (app₁ universalDefined (dt_var 0)))
        (app₂ lowDefined (dt_const r) (dt_var 0))))
    (dp_eq (dt_var 0) (dt_const chosen))

def Read (P : M → Prop) (c e : M) :=
  ∃ key, Key.Graph (num 0) e c key ∧ BooleanValue.Truth P key

theorem defined (predicate : Definable P) : Definable₂ (Read P) := by
  unfold Definable₂ Read
  apply dp_ex
  exact dp_and
    (app₄ Key.defGraph (dt_const (num 0)) (dt_var 2) (dt_var 1) (dt_var 0))
    (app₁ (BooleanValue.truthDef predicate) (dt_var 0))

theorem readAt (graph : Key.Graph (num 0) e c key) :
    Read P c e ↔ BooleanValue.Truth P key := by
  constructor
  · rintro ⟨other,second,yes⟩
    rwa [Key.unique second graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

theorem implication (predicate : Definable P) (a b e : M) :
    Read P (atom 3 a b) e ↔ (Read P a e → Read P b e) := by
  obtain ⟨key,graph⟩ := Key.total e (atom 3 a b) (num 0)
  obtain ⟨q,t,rfl,left,right⟩ := graph.imp
  exact (readAt graph).trans
    ((BooleanValue.truthImplication predicate q t).trans
      (imp_congr (readAt left).symm (readAt right).symm))

theorem fresh {j z g : M} (wf : WF c) (absent : Absent j c)
    (change : Assignment.Change e j z g) : Read P c e ↔ Read P c g := by
  obtain ⟨key,left⟩ := Key.total e c (num 0)
  obtain ⟨other,right⟩ := Key.total g c (num 0)
  have same := Key.absentChange wf absent change left right
  rw [readAt left,readAt right,same]

theorem universalKey (graph : Key.Graph (num 0) e (atom 4 i a) key) :
    Universal key := by
  obtain ⟨scope,body,eq,_,_⟩ := graph.all
  exact ⟨i,body,eq⟩

theorem lowAt (wf : WF c) (graph : Key.Graph (num 0) e c key)
    (rank : Degree c s) : Low r key ↔ le s r := by
  constructor
  · rintro ⟨d,f,t,_,other,otherRank,small⟩
    have same := Key.measureCoincide wf graph other rank otherRank
    rwa [← same] at small
  · exact fun small => ⟨c,e,s,wf,graph,rank,small⟩

/-- Every source spelling of the chosen key is raised together. -/
theorem head (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree (atom 4 i a) s) :
    Read (Terminal P r chosen) (atom 4 i a) e ↔
      (Read P (atom 4 i a) e ∧ le s r) ∨ key = chosen := by
  have leaf : Free.Leaf key := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have original : Read P (atom 4 i a) e ↔ P key :=
    (readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have kept : (¬ Universal key ∨ Low r key) ↔ le s r := by
    constructor
    · rintro (no | low)
      · exact (no (universalKey graph)).elim
      · exact (lowAt (RawTree.wfAllIntro i wf) graph rank).mp low
    · exact fun low => .inr ((lowAt (RawTree.wfAllIntro i wf) graph rank).mpr low)
  exact ((readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate r chosen) leaf)).trans
      (or_congr (and_congr original.symm kept) Iff.rfl)

/-- The comparison uses source degree and all Boolean leaves. It
does not compare the numerical magnitude of the two key codes. -/
theorem lowerTruth (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P r chosen) key ↔ BooleanValue.Truth P key := by
  let R := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (BooleanValue.Truth (Terminal P r chosen) key ↔ BooleanValue.Truth P key)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff
      (app₁ (BooleanValue.truthDef (terminalDefined predicate r chosen)) (dt_var 0))
      (app₁ (BooleanValue.truthDef predicate) (dt_var 0))
  suffices R c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      BooleanValue.Truth (Terminal P r chosen) key ↔ BooleanValue.Truth P key := by
    obtain ⟨wf,s,rank,small⟩ := RankBoolean.leafFamily member leaf
    have low : Low r key := (lowAt wf graph rank).mpr (.inl small)
    have different : key ≠ chosen := by
      intro same
      have ranks := Key.measureCoincide formed origin (same ▸ graph) degree rank
      rw [← ranks] at small
      exact lt_irrefl _ small
    have equal : Terminal P r chosen key ↔ P key := by
      constructor
      · rintro (⟨yes,_⟩ | same)
        · exact yes
        · exact (different same).elim
      · exact fun yes => .inl ⟨yes,.inr low⟩
    exact (BooleanValue.truthLeaf (terminalDefined predicate r chosen)
      (Key.leaf graph leaf)).trans
      (equal.trans (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined predicate r chosen) q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative predicate q).symm)
  · obtain ⟨q,t,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined predicate r chosen) q t).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) t children.2 right)).trans
        (BooleanValue.truthImplication predicate q t).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem lowerRead (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) :
    Read (Terminal P r chosen) c f ↔ Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans (readAt graph).symm)

/-- A formerly valid raw instance can fail only at the chosen
universal class. Its actual substituted conclusion was already false
in the original Boolean reading, strictly below the chosen degree. -/
theorem instanceFailure (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (old : Read P (KeyTruth.instCode x a d) e)
    (failed : ¬ Read (Terminal P r chosen) (KeyTruth.instCode x a d) e) :
    Key.Graph (num 0) e (atom 4 x a) chosen ∧
      RankSlice.Family r d ∧ ¬ Read P d e := by
  have before := (implication predicate (atom 4 x a) d e).mp old
  have bad : ¬ (Read (Terminal P r chosen) (atom 4 x a) e →
      Read (Terminal P r chosen) d e) :=
    fun clause => failed ((implication (terminalDefined predicate r chosen)
      (atom 4 x a) d e).mpr clause)
  have yes : Read (Terminal P r chosen) (atom 4 x a) e := by
    apply Classical.byContradiction
    intro no
    exact bad (fun yes => (no yes).elim)
  have no : ¬ Read (Terminal P r chosen) d e :=
    fun yes => bad (fun _ => yes)
  obtain ⟨key,graph⟩ := Key.total e (atom 4 x a) (num 0)
  obtain ⟨s,rank⟩ := KeyDegree.total (atom 4 x a)
  obtain ⟨t,targetRank⟩ := KeyDegree.total d
  have targetWF := RawTree.substWF wf sub
  have child := KeyDegree.substitutedBelow wf safe sub rank targetRank
  have same : key = chosen := by
    rcases (head predicate wf graph rank).mp yes with ⟨previous,small⟩ | same
    · have member : RankSlice.Family r d :=
        ⟨targetWF,t,targetRank,lt_of_lt_of_le child small⟩
      exact (no ((lowerRead predicate formed degree origin
        (RankBoolean.base member)).mpr (before previous))).elim
    · exact same
  have chosenGraph : Key.Graph (num 0) e (atom 4 x a) chosen := same ▸ graph
  have ranks := Key.measureCoincide formed origin chosenGraph degree rank
  have member : RankSlice.Family r d := by
    refine ⟨targetWF,t,targetRank,?_⟩
    rwa [← ranks] at child
  exact ⟨chosenGraph,member,fun old =>
    no ((lowerRead predicate formed degree origin (RankBoolean.base member)).mpr old)⟩


theorem fixedTerminal (predicate : Definable P)
    (selected : Universal chosen) (leaf : Free.Leaf key)
    (ordinary : ¬ Universal key) :
    BooleanValue.Truth (Terminal P r chosen) key ↔ BooleanValue.Truth P key := by
  have different : key ≠ chosen := fun equal => ordinary (equal.symm ▸ selected)
  have same : Terminal P r chosen key ↔ P key := by
    constructor
    · rintro (⟨yes,_⟩ | equal)
      · exact yes
      · exact (different equal).elim
    · exact fun yes => .inl ⟨yes,.inl ordinary⟩
  exact (BooleanValue.truthLeaf (terminalDefined predicate r chosen) leaf).trans
    (same.trans (BooleanValue.truthLeaf predicate leaf).symm)

theorem equalKeyOrdinary {j : M}
    (graph : Key.Graph (num 0) e (atom 0 i j) key) : ¬ Universal key := by
  obtain ⟨q,t,rfl,_,_⟩ := graph.eq
  rintro ⟨j,a,equal⟩
  have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj equal).1
  omega

theorem memberKeyOrdinary {j : M}
    (graph : Key.Graph (num 0) e (atom 1 i j) key) : ¬ Universal key := by
  obtain ⟨q,t,rfl,_,_⟩ := graph.mem
  rintro ⟨j,a,equal⟩
  have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj equal).1
  omega

/-- A positive leaf can be lost only by clearing a strictly higher
universal. This is an actual source-marker obstruction, not a claim
that a merely false Boolean bit is a negative certificate. -/
theorem positiveLoss (predicate : Definable P) (selected : Universal chosen)
    (wf : WF c) (leaf : Free.Leaf c) (old : Read P c e)
    (lost : ¬ Read (Terminal P r chosen) c e) :
    ∃ i a s, c = atom 4 i a ∧ Degree c s ∧ lt r s := by
  obtain ⟨i,a,kind⟩ := leaf
  rcases kind with rfl | rfl | rfl
  · obtain ⟨key,graph⟩ := Key.total e (atom 0 i a) (num 0)
    have same := fixedTerminal (r := r) predicate selected
      (Key.leaf graph ⟨i,a,.inl rfl⟩) (equalKeyOrdinary graph)
    exact (lost ((readAt graph).mpr (same.mpr ((readAt graph).mp old)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 1 i a) (num 0)
    have same := fixedTerminal (r := r) predicate selected
      (Key.leaf graph ⟨i,a,.inr (.inl rfl)⟩) (memberKeyOrdinary graph)
    exact (lost ((readAt graph).mpr (same.mpr ((readAt graph).mp old)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
    obtain ⟨s,rank⟩ := KeyDegree.total (atom 4 i a)
    have large : ¬ le s r := fun small =>
      lost ((head predicate (NormImages.wfAll wf) graph rank).mpr (.inl ⟨old,small⟩))
    have high : lt r s := Classical.byContradiction fun no => large (le_of_not_lt no)
    exact ⟨i,a,s,rfl,rank,high⟩

/-- A negative leaf can be lost only in the one raised key class.
All other negative leaves survive, including every cleared high head. -/
theorem negativeGain (predicate : Definable P) (selected : Universal chosen)
    (wf : WF c) (leaf : Free.Leaf c) (old : ¬ Read P c e)
    (gained : Read (Terminal P r chosen) c e) :
    Key.Graph (num 0) e c chosen := by
  obtain ⟨i,a,kind⟩ := leaf
  rcases kind with rfl | rfl | rfl
  · obtain ⟨key,graph⟩ := Key.total e (atom 0 i a) (num 0)
    have same := fixedTerminal (r := r) predicate selected
      (Key.leaf graph ⟨i,a,.inl rfl⟩) (equalKeyOrdinary graph)
    exact (old ((readAt graph).mpr (same.mp ((readAt graph).mp gained)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 1 i a) (num 0)
    have same := fixedTerminal (r := r) predicate selected
      (Key.leaf graph ⟨i,a,.inr (.inl rfl)⟩) (memberKeyOrdinary graph)
    exact (old ((readAt graph).mpr (same.mp ((readAt graph).mp gained)))).elim
  · obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
    obtain ⟨s,rank⟩ := KeyDegree.total (atom 4 i a)
    rcases (head predicate (NormImages.wfAll wf) graph rank).mp gained with
      ⟨yes,_⟩ | same
    · exact (old yes).elim
    · exact same ▸ graph

#print axioms terminalDefined
#print axioms lowerTruth
#print axioms instanceFailure
#print axioms positiveLoss
#print axioms negativeGain
end LTF.RULES.RankTail.Patch
