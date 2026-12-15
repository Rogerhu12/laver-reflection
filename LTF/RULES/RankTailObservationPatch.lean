import LTF.RULES.RankTailImageReading
import LTF.RULES.KeyPointBound
import LTF.RULES.RankTailFiniteCut

/-! A lower invisible-key raise can keep exactly the original
visible priorities through a prescribed degree. The protected keys
have a real finite image code. Their high own clauses remain an
explicit possible failure branch. -/
namespace LTF.RULES.RankTail.ObservationPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h nodes priority degree chosen c e key root rootEnv : M}

def Visible (h nodes key : M) :=
  ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
    lt (pair c e) nodes ∧ Key.Graph (num 0) e c key

def Protected (h nodes priority key : M) :=
  Visible h nodes key ∧ Patch.Low priority key

def Terminal (P : M → Prop) (h nodes priority degree chosen key : M) :=
  (P key ∧ (Protected h nodes priority key ∨
    ¬ Patch.Universal key ∨ Patch.Low degree key)) ∨ key = chosen

theorem visibleDefined (h nodes : M) : Definable (Visible h nodes (M := M)) := by
  unfold Definable Visible
  apply dp_ex
  apply dp_ex
  exact dp_and (app₁ NormImages.wfDefined (dt_var 1))
    (dp_and (SelfInner.admittedDef (dt_const h) (dt_var 0))
      (dp_and (dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_const nodes))
        (app₄ Key.defGraph (dt_const (num 0))
          (dt_var 0) (dt_var 1) (dt_var 2))))

theorem protectedDefined (h nodes priority : M) :
    Definable (Protected h nodes priority (M := M)) := by
  unfold Definable Protected
  exact dp_and (app₁ (visibleDefined h nodes) (dt_var 0))
    (app₂ Patch.lowDefined (dt_const priority) (dt_var 0))

theorem terminalDefined (predicate : Definable P)
    (h nodes priority degree chosen : M) :
    Definable (Terminal P h nodes priority degree chosen) := by
  unfold Definable Terminal
  exact dp_or
    (dp_and (app₁ predicate (dt_var 0))
      (dp_or (app₁ (protectedDefined h nodes priority) (dt_var 0))
        (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 0)))
          (app₂ Patch.lowDefined (dt_const degree) (dt_var 0)))))
    (dp_eq (dt_var 0) (dt_const chosen))

/-- The protected class is a bounded internal bit set, despite the
existential source spelling in its definition. -/
theorem protectedCode (h nodes priority : M) :
    ∃ bound code, lt code (pow (num 2) bound) ∧
      ∀ key, bit code key ↔ Protected h nodes priority key := by
  obtain ⟨bound,keys⟩ := Key.pointBound nodes
  obtain ⟨code,small,records⟩ :=
    Coded.boundedCode (protectedDefined h nodes priority) bound (by
      intro key source
      obtain ⟨c,e,_,_,point,origin⟩ := source.1
      exact keys c e key point origin)
  exact ⟨bound,code,small,records⟩

private theorem keptAtLeaf (invisible : ¬ Visible h nodes chosen)
    (visible : Visible h nodes key) (low : Patch.Low priority key) :
    Terminal P h nodes priority degree chosen key ↔ P key := by
  constructor
  · rintro (⟨before,_⟩ | same)
    · exact before
    · exact (invisible (same ▸ visible)).elim
  · exact fun before => .inl ⟨before,.inl ⟨visible,low⟩⟩

private theorem hullAgreement {Q : M → Prop} {level : M}
    (first : Definable P) (second : Definable Q)
    (leaves : ∀ d, RankBoolean.Hull level d → Free.Leaf d →
      lt (pair d e) nodes →
        (Truncate.Read P d e ↔ Truncate.Read Q d e))
    (member : RankBoolean.Hull level c) (small : lt (pair c e) nodes) :
    Truncate.Read P c e ↔ Truncate.Read Q c e := by
  let R := fun c => RankBoolean.Hull level c → lt (pair c e) nodes →
    (Truncate.Read P c e ↔ Truncate.Read Q c e)
  have dp : Definable R := by
    unfold Definable R
    apply dp_imp (app₁ (RankBoolean.defined level) (dt_var 0))
    apply dp_imp (dp_lt (dt_pair (dt_var 0) (dt_const e)) (dt_const nodes))
    exact dp_iff
      (app₂ (Truncate.defined first) (dt_var 0) (dt_const e))
      (app₂ (Truncate.defined second) (dt_var 0) (dt_const e))
  suffices R c from this member small
  apply strong_induction_on c dp
  intro c ih member small
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact leaves _ member ⟨a,b,.inl rfl⟩ small
  · exact leaves _ member ⟨a,b,.inr (.inl rfl)⟩ small
  · have point := MultiArchiveMax.pointSmall (.inl (Choice.negSmall a)) small
    exact (Truncate.negation first a e).trans
      ((not_congr (ih a (Choice.negSmall a) (RankBoolean.negative member) point)).trans
        (Truncate.negation second a e).symm)
  · have children := RankBoolean.implication member
    have leftPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.leftSmall 3 a b)) small
    have rightPoint := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 a b)) small
    exact (Truncate.implication first a b e).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) children.1 leftPoint)
        (ih b (Choice.rightSmall 3 a b) children.2 rightPoint)).trans
        (Truncate.implication second a b e).symm)
  · exact leaves _ member ⟨a,b,.inr (.inr rfl)⟩ small

/-- Every old visible Boolean condition whose leaves have degree at
most priority is kept literally, even when the new key is lower. -/
theorem priorityRead (predicate : Definable P)
    (invisible : ¬ Visible h nodes chosen)
    (member : RankBoolean.Hull (S priority) c)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair c e) nodes) :
    Truncate.Read (Terminal P h nodes priority degree chosen) c e ↔
      Truncate.Read P c e := by
  have transformed := terminalDefined predicate h nodes priority degree chosen
  apply hullAgreement transformed predicate ?_ member small
  intro d below leaf point
  obtain ⟨wf,rank,atRank,lower⟩ := RankBoolean.leafFamily below leaf
  obtain ⟨key,origin⟩ := Key.total e d (num 0)
  have visible : Visible h nodes key := ⟨d,e,wf,typed,point,origin⟩
  have low : Patch.Low priority key :=
    (Patch.lowAt wf origin atRank).mpr (lt_succ.mp lower)
  exact (Truncate.readAt origin).trans
    ((BooleanValue.truthLeaf transformed (Key.leaf origin leaf)).trans
      ((keptAtLeaf invisible visible low).trans
        ((BooleanValue.truthLeaf predicate (Key.leaf origin leaf)).symm.trans
          (Truncate.readAt origin).symm)))

/-- The usual strict-degree comparison survives the finite protected
archive. It does not assert preservation above the raised degree. -/
theorem lowerRead (predicate : Definable P)
    (formed : WF root) (rank : Degree root degree)
    (selected : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull degree c) :
    Truncate.Read (Terminal P h nodes priority degree chosen) c e ↔
      Truncate.Read P c e := by
  have transformed := terminalDefined predicate h nodes priority degree chosen
  apply hullAgreement (nodes := S (pair c e)) transformed predicate ?_
    member (lt_succ_self _)
  intro d below leaf _
  obtain ⟨wf,s,atRank,lower⟩ := RankBoolean.leafFamily below leaf
  obtain ⟨key,origin⟩ := Key.total e d (num 0)
  have low : Patch.Low degree key := (Patch.lowAt wf origin atRank).mpr (.inl lower)
  have different : key ≠ chosen := by
    intro same
    have equal := Key.measureCoincide formed selected (same ▸ origin) rank atRank
    rw [← equal] at lower
    exact lt_irrefl _ lower
  have terminals : Terminal P h nodes priority degree chosen key ↔ P key := by
    constructor
    · rintro (⟨before,_⟩ | same)
      · exact before
      · exact (different same).elim
    · exact fun before => .inl ⟨before,.inr (.inr low)⟩
  exact (Truncate.readAt origin).trans
    ((BooleanValue.truthLeaf transformed (Key.leaf origin leaf)).trans
      (terminals.trans
        ((BooleanValue.truthLeaf predicate (Key.leaf origin leaf)).symm.trans
          (Truncate.readAt origin).symm)))

theorem head {i a s : M} (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree (atom 4 i a) s) :
    Truncate.Read (Terminal P h nodes priority degree chosen) (atom 4 i a) e ↔
      (Truncate.Read P (atom 4 i a) e ∧
        (Protected h nodes priority key ∨ le s degree)) ∨ key = chosen := by
  have leaf := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have original : Truncate.Read P (atom 4 i a) e ↔ P key :=
    (Truncate.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have keep : (Protected h nodes priority key ∨
      ¬ Patch.Universal key ∨ Patch.Low degree key) ↔
        Protected h nodes priority key ∨ le s degree := by
    constructor
    · rintro (keptSource | ordinary | low)
      · exact .inl keptSource
      · exact (ordinary (Patch.universalKey graph)).elim
      · exact .inr ((Patch.lowAt (RawTree.wfAllIntro i wf) graph rank).mp low)
    · rintro (keptSource | low)
      · exact .inl keptSource
      · exact .inr (.inr ((Patch.lowAt (RawTree.wfAllIntro i wf) graph rank).mpr low))
  exact ((Truncate.readAt graph).trans
    (BooleanValue.truthLeaf
      (terminalDefined predicate h nodes priority degree chosen) leaf)).trans
    (or_congr (and_congr original.symm keep) Iff.rfl)

/-- All three raw quantified clause kinds have the same exact
failure split. The keptSource branch names a genuine visible key
above the new degree and at most the original priority. -/
theorem clauseFailure {headCode tail env : M}
    (predicate : Definable P)
    (formed : WF root) (rank : Degree root degree)
    (selected : Key.Graph (num 0) rootEnv root chosen)
    (law : FiniteCut.Clause headCode tail)
    (old : Truncate.Read P headCode env → Truncate.Read P tail env)
    (yes : Truncate.Read (Terminal P h nodes priority degree chosen) headCode env)
    (no : ¬ Truncate.Read (Terminal P h nodes priority degree chosen) tail env) :
    (Key.Graph (num 0) env headCode chosen ∧ RankBoolean.Hull degree tail ∧
      ¬ Truncate.Read P tail env) ∨
    ∃ key s, Key.Graph (num 0) env headCode key ∧ Degree headCode s ∧
      lt degree s ∧ le s priority ∧ Visible h nodes key ∧
      Truncate.Read P headCode env ∧ Truncate.Read P tail env := by
  obtain ⟨i,a,equal,wf⟩ := law.universalHead
  subst headCode
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i a) (num 0)
  obtain ⟨s,headRank⟩ := KeyDegree.total (atom 4 i a)
  rcases (head predicate wf graph headRank).mp yes with ⟨before,kept⟩ | same
  · have high : ¬ le s degree := by
      intro below
      exact no ((lowerRead predicate formed rank selected
        (RankBoolean.mono (law.lower headRank) below)).mpr (old before))
    rcases kept with keptSource | below
    · refine .inr ⟨key,s,graph,headRank,
        Classical.byContradiction (fun denied => high (le_of_not_lt denied)),?_,
        keptSource.1,before,old before⟩
      exact (Patch.lowAt (RawTree.wfAllIntro i wf) graph headRank).mp keptSource.2
    · exact (high below).elim
  · have origin : Key.Graph (num 0) env (atom 4 i a) chosen := same ▸ graph
    have equal := Key.measureCoincide formed selected origin rank headRank
    have actualRank : Degree (atom 4 i a) degree := by
      rwa [← equal] at headRank
    have member := law.lower actualRank
    exact .inl ⟨origin,member,fun before =>
      no ((lowerRead predicate formed rank selected member).mpr before)⟩

theorem negativeGain (predicate : Definable P)
    (leaf : Free.Leaf c) (before : ¬ Truncate.Read P c e)
    (after : Truncate.Read (Terminal P h nodes priority degree chosen) c e) :
    Key.Graph (num 0) e c chosen := by
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  have keyLeaf := Key.leaf graph leaf
  have yes := (BooleanValue.truthLeaf
    (terminalDefined predicate h nodes priority degree chosen) keyLeaf).mp
      ((Truncate.readAt graph).mp after)
  rcases yes with ⟨old,_⟩ | same
  · exact (before ((Truncate.readAt graph).mpr
      ((BooleanValue.truthLeaf predicate keyLeaf).mpr old))).elim
  · exact same ▸ graph

theorem uniform (h nodes priority degree chosen : M) :
    Definable₂ (fun z key : M =>
      Terminal (Coded.Terminal z) h nodes priority degree chosen key) := by
  unfold Definable₂ Terminal
  exact dp_or
    (dp_and (app₂ Coded.terminalUniform (dt_var 0) (dt_var 1))
      (dp_or (app₁ (protectedDefined h nodes priority) (dt_var 1))
        (dp_or (dp_not (app₁ Patch.universalDefined (dt_var 1)))
          (app₂ Patch.lowDefined (dt_const degree) (dt_var 1)))))
    (dp_eq (dt_var 1) (dt_const chosen))

#print axioms protectedCode
#print axioms priorityRead
#print axioms lowerRead
#print axioms clauseFailure
#print axioms negativeGain
end LTF.RULES.RankTail.ObservationPatch
