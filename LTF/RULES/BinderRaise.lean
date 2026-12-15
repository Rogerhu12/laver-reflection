import LTF.RULES.BinderRepair
import LTF.RULES.RankBoolean

/-! Raise one actual universal key after its old negative sources have
been excluded. Every original signed support still has an actual
completion. All Boolean combinations of strictly lower-degree leaves
are unchanged, at every assignment. -/
namespace LTF.RULES.BinderRaise
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e f g c d key chosen k t p s z : M}

def Terminal (h i e k t chosen key : M) :=
  BinderGlobal.Terminal h i e k t key ∨ key = chosen

theorem terminalDefined (h i e k t chosen : M) :
    Definable (Terminal h i e k t chosen) := by
  unfold Definable Terminal
  apply dp_or
  · apply app₁ (BinderGlobal.terminalDefined h i e k t)
    apply dt_var
  apply dp_eq
  · apply dt_var
  · apply dt_const

def Truth (h i e k t chosen key : M) :=
  BooleanValue.Truth (Terminal h i e k t chosen) key

theorem truthDefined (h i e k t chosen : M) :
    Definable (Truth h i e k t chosen) :=
  BooleanValue.truthDef (terminalDefined h i e k t chosen)

theorem truthLeaf (leaf : Free.Leaf key) :
    Truth h i e k t chosen key ↔ Terminal h i e k t chosen key :=
  BooleanValue.truthLeaf (terminalDefined h i e k t chosen) leaf

theorem chosenTrue (leaf : Free.Leaf chosen) : Truth h i e k t chosen chosen :=
  (truthLeaf leaf).mpr (.inr rfl)

theorem completeSource (table : Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) f) (n : M) :
    ∃ w, Free.Compatible p s n f w ∧
      ∀ c key, lt c n → WF c → Key.Graph (num 0) f c key →
        (bit w c ↔ Truth h i e k t chosen key) := by
  obtain ⟨bound,low⟩ := CodeMap.bounded (Key.defined (num 0) f)
    (Key.morphism (num 0) f) n
  obtain ⟨v,vt⟩ := BooleanValue.complete (terminalDefined h i e k t chosen) bound
  have asserted (c key : M) (small : lt c n) (wf : WF c) (leaf : Free.Leaf c)
      (graph : Key.Graph (num 0) f c key) :
      (mark p c f → bit v key) ∧ (mark s c f → ¬ bit v key) := by
    have read : bit v key ↔ Terminal h i e k t chosen key :=
      (vt.read (low c key small graph)).trans (truthLeaf (Key.leaf graph leaf))
    constructor
    · intro hit
      have yes := (BinderGlobal.signs table wf admitted graph).1
        (live.positive (Free.byPositive hit))
      exact read.mpr (.inl ((BinderGlobal.truthLeaf (Key.leaf graph leaf)).mp yes))
    · intro hit bitAt
      have no := live.negative (Free.byNegative hit)
      rcases read.mp bitAt with old | equal
      · exact (BinderGlobal.signs table wf admitted graph).2 no
          ((BinderGlobal.truthLeaf (Key.leaf graph leaf)).mpr old)
      · exact excluded c f wf admitted (equal ▸ graph) no
  obtain ⟨w,compatible,reads⟩ := CodeMap.pullFamily
    (Key.defined (num 0) f) NormImages.wfDefined (Key.morphism (num 0) f)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun c key small _ graph => low c key small graph) vt.1 asserted
  exact ⟨w,compatible,fun c key small wc graph =>
    (reads c key small wc graph).trans (vt.read (low c key small graph))⟩

theorem signs (table : Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (wf : WF c) (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f c key) :
    (Free.Positive (names h) (chart selector) c f → Truth h i e k t chosen key) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Truth h i e k t chosen key) := by
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp yes
    obtain ⟨w,compatible,reads⟩ := completeSource table excluded live admitted (S c)
    exact (reads c key (lt_succ_self c) wf graph).mp ((forced w compatible).mpr trivial)
  · intro no yes
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp no
    obtain ⟨w,compatible,reads⟩ := completeSource table excluded live admitted (S c)
    exact (forced w compatible).mp ((reads c key (lt_succ_self c) wf graph).mpr yes)

def Read (h i e k t chosen c f : M) :=
  ∃ key, Key.Graph (num 0) f c key ∧ Truth h i e k t chosen key

theorem defined (h i e k t chosen : M) :
    Definable₂ (Read h i e k t chosen) := by
  unfold Definable₂ Read
  apply dp_ex
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  apply app₁ (truthDefined h i e k t chosen)
  apply dt_var

theorem readAt (graph : Key.Graph (num 0) f c key) :
    Read h i e k t chosen c f ↔ Truth h i e k t chosen key := by
  constructor
  · rintro ⟨q,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

theorem fresh (wf : WF c) (absent : Absent j c)
    (step : Assignment.Change f j z g) :
    Read h i e k t chosen c f ↔ Read h i e k t chosen c g := by
  obtain ⟨p,left⟩ := Key.total f c (num 0)
  obtain ⟨q,right⟩ := Key.total g c (num 0)
  have same := Key.absentChange wf absent step left right
  rw [readAt left,readAt right,same]

/-- The whole Boolean formula may have large degree. Only the ranks
of its terminal leaves matter for preservation. -/
theorem below {rootCode rootEnv r : M}
    (formed : WF rootCode) (degree : KeyDegree.Degree rootCode r)
    (origin : Key.Graph (num 0) rootEnv rootCode chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    Truth h i e k t chosen key ↔ BinderGlobal.Truth h i e k t key := by
  let R := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (Truth h i e k t chosen key ↔ BinderGlobal.Truth h i e k t key)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · apply app₁ (RankBoolean.defined r)
      apply dt_var
    apply dp_imp
    · apply app₄ Key.defGraph
      · apply dt_const
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_iff
    · apply app₁ (truthDefined h i e k t chosen)
      apply dt_var
    · apply app₁ (BinderGlobal.truthDefined h i e k t)
      apply dt_var
  suffices R c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      Truth h i e k t chosen key ↔ BinderGlobal.Truth h i e k t key := by
    obtain ⟨_,s,rank,low⟩ := RankBoolean.leafFamily member leaf
    have different : key ≠ chosen := by
      intro equal
      have same := Key.measureCoincide formed origin (equal ▸ graph) degree rank
      rw [← same] at low
      exact lt_irrefl _ low
    have terminal : Terminal h i e k t chosen key ↔ BinderGlobal.Terminal h i e k t key := by
      constructor
      · rintro (yes | equal)
        · exact yes
        · exact (different equal).elim
      · exact Or.inl
    exact (truthLeaf (Key.leaf graph leaf)).trans
      (terminal.trans (BinderGlobal.truthLeaf (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined h i e k t chosen) q).trans
      ((not_congr (ih a (Choice.negSmall a) q
        (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative (BinderGlobal.terminalDefined h i e k t) q).symm)
  · obtain ⟨q,s,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined h i e k t chosen) q s).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) s children.2 right)).trans
        (BooleanValue.truthImplication (BinderGlobal.terminalDefined h i e k t) q s).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem readBelow {rootCode rootEnv r : M}
    (formed : WF rootCode) (degree : KeyDegree.Degree rootCode r)
    (origin : Key.Graph (num 0) rootEnv rootCode chosen)
    (member : RankBoolean.Hull r c) :
    Read h i e k t chosen c f ↔ BinderGlobal.Read h i e k t c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((below formed degree origin member graph).trans (BinderGlobal.readAt graph).symm)

def Seed (h i e k t chosen c f : M) :=
  (WF c ∧ Read h i e k t chosen c f) ∨
    (¬ WF c ∧ Free.Positive (names h) (chart selector) c f)

theorem seedDefined (h i e k t chosen : M) :
    Definable₂ (Seed h i e k t chosen) := by
  unfold Definable₂ Seed
  apply dp_or
  · apply dp_and
    · apply app₁ NormImages.wfDefined
      apply dt_var
    · apply app₂ (defined h i e k t chosen) <;> apply dt_var
  · apply dp_and
    · apply dp_not
      apply app₁ NormImages.wfDefined
      apply dt_var
    · apply DistCode.positiveDef selector
      · apply dt_const
      · apply dt_var
      · apply dt_var

theorem seedPositive (table : Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (admitted : Assignment.Admissible (names h) f)
    (yes : Free.Positive (names h) (chart selector) c f) : Seed h i e k t chosen c f := by
  by_cases wf : WF c
  · obtain ⟨key,graph⟩ := Key.total f c (num 0)
    exact .inl ⟨wf,key,graph,(signs table excluded wf admitted graph).1 yes⟩
  · exact .inr ⟨wf,yes⟩

theorem seedNegative (table : Table h i e k t)
    (excluded : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f)
    (admitted : Assignment.Admissible (names h) f)
    (no : Free.Negative (names h) (chart selector) c f) : ¬ Seed h i e k t chosen c f := by
  rintro (⟨wf,key,graph,yes⟩ | ⟨_,yes⟩)
  · exact (signs table excluded wf admitted graph).2 no yes
  · exact Free.exclude yes no

theorem seedFresh (wf : WF c) (absent : Absent j c)
    (step : Assignment.Change f j z g) :
    Seed h i e k t chosen c f ↔ Seed h i e k t chosen c g := by
  have left : Seed h i e k t chosen c f ↔ Read h i e k t chosen c f := by
    simp [Seed,wf]
  have right : Seed h i e k t chosen c g ↔ Read h i e k t chosen c g := by
    simp [Seed,wf]
  exact left.trans ((fresh wf absent step).trans right.symm)

#print axioms completeSource
#print axioms below
#print axioms seedPositive
#print axioms seedFresh
end LTF.RULES.BinderRaise
