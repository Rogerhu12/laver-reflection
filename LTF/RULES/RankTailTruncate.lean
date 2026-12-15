import LTF.RULES.RankTailBudget
import LTF.RULES.BooleanValue
import LTF.RULES.RankBoolean
import LTF.RULES.KeySubstitution
import LTF.RULES.DistRank

/-! Strict degree truncation of a definable key reading. All atomic
keys are preserved; universal keys at or above the bound become false.
Boolean closure is recomputed, retaining every strictly lower Hull. -/
namespace LTF.RULES.RankTail.Truncate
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
  ∃ c e s, WF c ∧ Key.Graph (num 0) e c key ∧ Degree c s ∧ lt s r

def Terminal (P : M → Prop) (r key : M) :=
  P key ∧ (¬ Universal key ∨ Low r key)

theorem universalDefined : Definable (Universal (M := M)) := by
  unfold Definable Universal atom Key.boundKey
  repeat' first
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_ex

theorem lowDefined : Definable₂ (Low (M := M)) := by
  unfold Definable₂ Low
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

theorem terminalDefined (predicate : Definable P) (r : M) :
    Definable (Terminal P r) := by
  unfold Definable Terminal
  exact dp_and (app₁ predicate (dt_var 0))
    (dp_or (dp_not (app₁ universalDefined (dt_var 0)))
      (app₂ lowDefined (dt_const r) (dt_var 0)))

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
    (rank : Degree c s) : Low r key ↔ lt s r := by
  constructor
  · rintro ⟨d,f,t,_,other,otherRank,small⟩
    have same := Key.measureCoincide wf graph other rank otherRank
    rwa [← same] at small
  · exact fun small => ⟨c,e,s,wf,graph,rank,small⟩

/-- The same actual degree controls every spelling of a universal key. -/
theorem head (predicate : Definable P) (wf : WF a)
    (graph : Key.Graph (num 0) e (atom 4 i a) key)
    (rank : Degree (atom 4 i a) s) :
    Read (Terminal P r) (atom 4 i a) e ↔
      Read P (atom 4 i a) e ∧ lt s r := by
  have leaf : Free.Leaf key := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have original : Read P (atom 4 i a) e ↔ P key :=
    (readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have kept : (¬ Universal key ∨ Low r key) ↔ lt s r := by
    constructor
    · rintro (no | low)
      · exact (no (universalKey graph)).elim
      · exact (lowAt (RawTree.wfAllIntro i wf) graph rank).mp low
    · exact fun low => .inr ((lowAt (RawTree.wfAllIntro i wf) graph rank).mpr low)
  exact ((readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate r) leaf)).trans
      (and_congr original.symm kept)

/-- The comparison uses source degree and all Boolean leaves. It
does not compare the numerical magnitude of the two key codes. -/
theorem lowerTruth (predicate : Definable P)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P r) key ↔ BooleanValue.Truth P key := by
  let R := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (BooleanValue.Truth (Terminal P r) key ↔ BooleanValue.Truth P key)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff
      (app₁ (BooleanValue.truthDef (terminalDefined predicate r)) (dt_var 0))
      (app₁ (BooleanValue.truthDef predicate) (dt_var 0))
  suffices R c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      BooleanValue.Truth (Terminal P r) key ↔ BooleanValue.Truth P key := by
    obtain ⟨wf,s,rank,small⟩ := RankBoolean.leafFamily member leaf
    have low : Low r key := (lowAt wf graph rank).mpr small
    have equal : Terminal P r key ↔ P key :=
      ⟨And.left,fun yes => ⟨yes,.inr low⟩⟩
    exact (BooleanValue.truthLeaf (terminalDefined predicate r)
      (Key.leaf graph leaf)).trans
      (equal.trans (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined predicate r) q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative predicate q).symm)
  · obtain ⟨q,t,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined predicate r) q t).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) t children.2 right)).trans
        (BooleanValue.truthImplication predicate q t).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem lowerRead (predicate : Definable P)
    (member : RankBoolean.Hull r c) :
    Read (Terminal P r) c f ↔ Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((lowerTruth predicate member graph).trans (readAt graph).symm)

theorem negation (predicate : Definable P) (a e : M) :
    Read P (negCode a) e ↔ ¬ Read P a e := by
  obtain ⟨key,graph⟩ := Key.total e (negCode a) (num 0)
  obtain ⟨q,rfl,child⟩ := graph.neg
  exact (readAt graph).trans
    ((BooleanValue.truthNegative predicate q).trans (not_congr (readAt child).symm))

theorem ordinary (predicate : Definable P)
    (leaf : Free.Leaf c) (graph : Key.Graph (num 0) e c key)
    (atomic : ¬ Universal key) : Read (Terminal P r) c e ↔ Read P c e := by
  have same : Terminal P r key ↔ P key := ⟨And.left,fun yes => ⟨yes,.inl atomic⟩⟩
  exact ((readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate r) (Key.leaf graph leaf))).trans
      (same.trans ((readAt graph).trans
        (BooleanValue.truthLeaf predicate (Key.leaf graph leaf))).symm)

def AtomicAt (P : M → Prop) (e : M) :=
  ∀ x y z w, Diagonal.Lookup e x z → Diagonal.Lookup e y w →
    (Read P (atom 0 x y) e ↔ z = w)

theorem equality (predicate : Definable P) (atomic : AtomicAt P e) :
    AtomicAt (Terminal P r) e := by
  intro x y z w left right
  obtain ⟨key,graph⟩ := Key.total e (atom 0 x y) (num 0)
  have ordinaryKey : ¬ Universal key := by
    obtain ⟨q,t,rfl,_,_⟩ := graph.eq
    rintro ⟨i,a,equal⟩
    have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    omega
  exact (ordinary predicate ⟨x,y,.inl rfl⟩ graph ordinaryKey).trans
    (atomic x y z w left right)

theorem substitution (predicate : Definable P) (atomic : AtomicAt P e)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) :
    Read P (Norm.substitution x y a d) e := by
  apply (implication predicate (atom 0 x y) (atom 3 a d) e).mpr
  intro equal
  apply (implication predicate a d e).mpr
  intro yes
  obtain ⟨z,left⟩ := Diagonal.existsLookup e x
  obtain ⟨w,right⟩ := Diagonal.existsLookup e y
  have same := (atomic x y z w left right).mp equal
  have atY : Diagonal.Lookup e y z := same.symm ▸ right
  obtain ⟨q,first⟩ := Key.total e a (num 0)
  obtain ⟨t,second⟩ := Key.total e d (num 0)
  have replaced := Key.substituted wf safe sub
    (show SubstitutionEnv.Replaces x y e e from ⟨z,atY,⟨left,fun _ _ _ hit => hit⟩⟩)
    first second
  exact (readAt second).mpr (replaced ▸ ((readAt first).mp yes))

#print axioms head
#print axioms lowerRead
#print axioms equality
#print axioms substitution
end LTF.RULES.RankTail.Truncate
