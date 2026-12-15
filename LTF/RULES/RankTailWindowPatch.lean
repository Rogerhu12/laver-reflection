import LTF.RULES.RankTailWindowSources
import LTF.RULES.RankTailProtectedPatch
import LTF.RULES.RankTailTruncate

/-! Protect actual positive sources only inside their own degree
windows. The resulting patch preserves every relevant positive slice
mark and every strictly lower Boolean hull. A higher failed instance
still identifies a real source at the same degree's lookup window. -/
namespace LTF.RULES.RankTail.WindowPatch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open LTF.LA2.Checker (WF Safe Subst)
open Tower (names)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P Q : M → Prop}
variable {h p plan top r c d e f key chosen root rootEnv x y a s : M}

def Terminal (P : M → Prop) (h p plan top r chosen key : M) :=
  (P key ∧ (¬ Patch.Universal key ∨ Patch.Low r key ∨ Windows.Source h p plan top key)) ∨ key = chosen

theorem terminalDefined (predicate : Definable P) (h p plan top r chosen : M) :
    Definable (Terminal P h p plan top r chosen) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ predicate (dt_var 0))
      (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 0)))
        (dp_or (app₂ Patch.lowDefined (dt_const r) (dt_var 0))
          (app₁ (Windows.sourceDefined h p plan top) (dt_var 0)))))
    (dp_eq (dt_var 0) (dt_const chosen))

theorem lowerTruth (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P h p plan top r chosen) key ↔ BooleanValue.Truth P key := by
  apply Patch.Protected.hullAgreement (terminalDefined predicate h p plan top r chosen) predicate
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
    Patch.Read (Terminal P h p plan top r chosen) c f ↔ Patch.Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (Patch.readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans (Patch.readAt graph).symm)

theorem head (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 x a) key)
    (rank : Degree (atom 4 x a) s) :
    Patch.Read (Terminal P h p plan top r chosen) (atom 4 x a) e ↔
      (Patch.Read P (atom 4 x a) e ∧ (le s r ∨ Windows.Source h p plan top key)) ∨ key = chosen := by
  have leaf : Free.Leaf key := Key.leaf graph ⟨x,a,.inr (.inr rfl)⟩
  have original : Patch.Read P (atom 4 x a) e ↔ P key :=
    (Patch.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have kept : (¬ Patch.Universal key ∨ Patch.Low r key ∨ Windows.Source h p plan top key) ↔
      le s r ∨ Windows.Source h p plan top key := by
    constructor
    · rintro (no | low | source)
      · exact (no (Patch.universalKey graph)).elim
      · exact .inl ((Patch.lowAt (RawTree.wfAllIntro x wf) graph rank).mp low)
      · exact .inr source
    · rintro (low | source)
      · exact .inr (.inl ((Patch.lowAt (RawTree.wfAllIntro x wf) graph rank).mpr low))
      · exact .inr (.inr source)
  exact ((Patch.readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate h p plan top r chosen) leaf)).trans
      (or_congr (and_congr original.symm kept) Iff.rfl)

theorem sourceKept (predicate : Definable P)
    (leaf : Free.Leaf c) (graph : Key.Graph (num 0) e c key)
    (source : Windows.Source h p plan top key) (old : Patch.Read P c e) :
    Patch.Read (Terminal P h p plan top r chosen) c e := by
  have yes : P key := (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mp
    ((Patch.readAt graph).mp old)
  exact (Patch.readAt graph).mpr
    ((BooleanValue.truthLeaf (terminalDefined predicate h p plan top r chosen)
      (Key.leaf graph leaf)).mpr (.inl ⟨yes,.inr (.inr source)⟩))

/-- The retained source is obtained from the actual extension Mask
and its exact slice. Its own degree window contains the query; the
numerical code of that extension Mask is never used as a budget. -/
theorem slicePositiveKept {challenge negative boundary u body : M}
    (predicate : Definable P) (certificate : Mask h challenge p negative)
    (slice : RankSlice.Slice p boundary u) (inside : le boundary top)
    (marked : mark u c f) (admitted : Assignment.Admissible (names h) f)
    (code : lt c (S body))
    (query : ∀ q, lt q boundary → ∀ window, Lookup plan q window →
      lt (pair body f) window)
    (old : Patch.Read P c f) :
    Patch.Read (Terminal P h p plan top r chosen) c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  have source := Windows.sliceSource slice inside marked admitted code query graph
  exact sourceKept predicate
    (certificate.leaf (.inl (slice.forget marked))) graph source old

theorem negativeGain (predicate : Definable P)
    (leaf : Free.Leaf c) (old : ¬ Patch.Read P c e)
    (gained : Patch.Read (Terminal P h p plan top r chosen) c e) :
    Key.Graph (num 0) e c chosen := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have yes := (BooleanValue.truthLeaf (terminalDefined predicate h p plan top r chosen)
    (Key.leaf graph leaf)).mp ((Patch.readAt graph).mp gained)
  rcases yes with ⟨previous,_⟩ | same
  · exact (old ((Patch.readAt graph).mpr
      ((BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).mpr previous))).elim
  · exact same ▸ graph

/-- Atomic equality is unchanged by either the window protection
or the raised universal class. -/
theorem equality (predicate : Definable P) (selected : Patch.Universal chosen)
    (atomic : Truncate.AtomicAt P e) :
    Truncate.AtomicAt (Terminal P h p plan top r chosen) e := by
  intro x y z w left right
  obtain ⟨key,graph⟩ := Key.total e (atom 0 x y) (num 0)
  have leaf := Key.leaf graph ⟨x,y,Or.inl rfl⟩
  have ordinary := Patch.equalKeyOrdinary graph
  have different : key ≠ chosen := fun same => ordinary (same.symm ▸ selected)
  have terminal : Terminal P h p plan top r chosen key ↔ P key := by
    constructor
    · rintro (⟨yes,_⟩ | same)
      · exact yes
      · exact (different same).elim
    · exact fun yes => .inl ⟨yes,.inl ordinary⟩
  have before : Truncate.Read P (atom 0 x y) e ↔ P key :=
    (Truncate.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have after : Truncate.Read (Terminal P h p plan top r chosen) (atom 0 x y) e ↔
      Terminal P h p plan top r chosen key :=
    (Truncate.readAt graph).trans
      (BooleanValue.truthLeaf (terminalDefined predicate h p plan top r chosen) leaf)
  exact after.trans (terminal.trans (before.symm.trans (atomic x y z w left right)))

/-- The second alternative names a real positive source key. Its
higher rank is proved, and its substituted target was true before the
patch but is false afterwards. -/
theorem instanceFailure (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (old : Patch.Read P (KeyTruth.instCode x a d) e)
    (failed : ¬ Patch.Read (Terminal P h p plan top r chosen) (KeyTruth.instCode x a d) e) :
    (Key.Graph (num 0) e (atom 4 x a) chosen ∧
      RankSlice.Family r d ∧ ¬ Patch.Read P d e) ∨
    (∃ key s, Key.Graph (num 0) e (atom 4 x a) key ∧
      Degree (atom 4 x a) s ∧ lt r s ∧ Windows.Source h p plan top key ∧
      Patch.Read P d e ∧ ¬ Patch.Read (Terminal P h p plan top r chosen) d e) := by
  have before := (Patch.implication predicate (atom 4 x a) d e).mp old
  have bad : ¬ (Patch.Read (Terminal P h p plan top r chosen) (atom 4 x a) e →
      Patch.Read (Terminal P h p plan top r chosen) d e) :=
    fun clause => failed ((Patch.implication (terminalDefined predicate h p plan top r chosen)
      (atom 4 x a) d e).mpr clause)
  have yes : Patch.Read (Terminal P h p plan top r chosen) (atom 4 x a) e := by
    apply Classical.byContradiction
    intro no
    exact bad (fun yes => (no yes).elim)
  have no : ¬ Patch.Read (Terminal P h p plan top r chosen) d e :=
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

#print axioms lowerTruth
#print axioms sourceKept
#print axioms slicePositiveKept
#print axioms negativeGain
#print axioms equality
#print axioms instanceFailure
end LTF.RULES.RankTail.WindowPatch
