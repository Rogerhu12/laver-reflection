import LTF.RULES.KeyReading
import LTF.RULES.DistCode
import LTF.RULES.LiveExtract

/-! Global value-key terminals with genuine original Free-positive
sources. This seed is Boolean and preserves the old signs. It does
not assert reverse universal evaluation or generalization. -/
namespace LTF.RULES.OldKeyReading
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h c d e f a b i z key p s cut : M}

def Origin (h key : M) :=
  ∃ c e, WF c ∧ Assignment.Admissible (names h) e ∧
    Key.Graph (num 0) e c key ∧ Free.Positive (names h) (chart selector) c e

theorem originDefined (h : M) : Definable (Origin h) := by
  unfold Definable Origin
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₁ NormImages.wfDefined
    apply dt_var
  apply dp_and
  · apply SelfInner.admittedDef
    · apply dt_const
    · apply dt_var
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  · apply DistCode.positiveDef selector
    · apply dt_const
    · apply dt_var
    · apply dt_var

def Truth (h key : M) := BooleanValue.Truth (Origin h) key

theorem truthDefined (h : M) : Definable (Truth h) :=
  BooleanValue.truthDef (originDefined h)

theorem truthLeaf (leaf : Free.Leaf key) : Truth h key ↔ Origin h key :=
  BooleanValue.truthLeaf (originDefined h) leaf

theorem negativeLeaf (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (graph : Key.Graph (num 0) e c key) (leaf : Free.Leaf c)
    (no : Free.Negative (names h) (chart selector) c e) : ¬ Truth h key := by
  intro trueKey
  obtain ⟨a,f,wa,af,other,yes⟩ := (truthLeaf (Key.leaf graph leaf)).mp trueKey
  exact KeyTruth.noOpposite wa wf af admitted (Key.Inside.zero f e) other graph
    (SelfInner.fromPositive yes) (SelfInner.fromNegative no)

theorem complete (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ w, Free.Compatible p s cut e w ∧
      ∀ c key, lt c cut → WF c → Key.Graph (num 0) e c key →
        (bit w c ↔ Truth h key) := by
  obtain ⟨bound,low⟩ := CodeMap.bounded (Key.defined (num 0) e)
    (Key.morphism (num 0) e) cut
  obtain ⟨t,table⟩ := BooleanValue.complete (originDefined h) bound
  have asserted (c key : M) (small : lt c cut) (wf : WF c) (leaf : Free.Leaf c)
      (graph : Key.Graph (num 0) e c key) :
      (mark p c e → bit t key) ∧ (mark s c e → ¬ bit t key) := by
    constructor
    · intro hit
      apply (table.read (low c key small graph)).mpr
      exact (truthLeaf (Key.leaf graph leaf)).mpr
        ⟨c,e,wf,admitted,graph,live.positive (Free.byPositive hit)⟩
    · intro hit yes
      exact negativeLeaf wf admitted graph leaf (live.negative (Free.byNegative hit))
        ((table.read (low c key small graph)).mp yes)
  obtain ⟨w,compatible,reads⟩ := CodeMap.pullFamily
    (Key.defined (num 0) e) NormImages.wfDefined (Key.morphism (num 0) e)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun c key small _ graph => low c key small graph) table.1 asserted
  exact ⟨w,compatible,fun c key small wf graph =>
    (reads c key small wf graph).trans (table.read (low c key small graph))⟩

def Read (h c e : M) := ∃ key, Key.Graph (num 0) e c key ∧ Truth h key

theorem defined (h : M) : Definable₂ (Read h) := by
  unfold Definable₂ Read
  apply dp_ex
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  · apply app₁ (truthDefined h)
    apply dt_var

theorem readAt (graph : Key.Graph (num 0) e c key) : Read h c e ↔ Truth h key := by
  constructor
  · rintro ⟨d,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨key,graph,yes⟩

theorem oldPositive (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (positive : Free.Positive (names h) (chart selector) c e) : Read h c e := by
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
  obtain ⟨w,table,reads⟩ := complete live admitted (S c)
  obtain ⟨key,graph⟩ := Key.total e c (num 0)
  exact ⟨key,graph,(reads c key (lt_succ_self c) wf graph).mp
    ((forced w table).mpr trivial)⟩

theorem oldNegative (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (negative : Free.Negative (names h) (chart selector) c e) : ¬ Read h c e := by
  rintro ⟨key,graph,yes⟩
  obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp negative
  obtain ⟨w,table,reads⟩ := complete live admitted (S c)
  exact (forced w table).mp ((reads c key (lt_succ_self c) wf graph).mpr yes)

theorem equality {x y z w : M}
    (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e x z) (right : Lookup e y w) : Read h (atom 0 x y) e ↔ z = w := by
  have wf := RawTree.wfEqIntro x y
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact oldNegative wf admitted ((Free.equality left right).2.mpr no) yes
  · exact fun yes => oldPositive wf admitted ((Free.equality left right).1.mpr yes)

theorem fresh (wf : WF c) (absent : Absent i c) (step : Assignment.Change e i z f) :
    Read h c e ↔ Read h c f := by
  obtain ⟨a,left⟩ := Key.total e c (num 0)
  obtain ⟨b,right⟩ := Key.total f c (num 0)
  have same := Key.absentChange wf absent step left right
  rw [readAt left,readAt right,same]

theorem universal (wf : WF a) (source : Read h (atom 4 i a) e)
    (domain : names h z) (step : Assignment.Change e i z f) : Read h a f := by
  obtain ⟨key,graph,yes⟩ := source
  obtain ⟨c,g,wc,ag,other,positive⟩ :=
    (truthLeaf (Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩)).mp yes
  obtain ⟨u,bodyKey,rfl,adds,body⟩ := graph.all
  obtain ⟨b,u',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun j => (adds' j).trans (adds j).symm)
  obtain ⟨g',change⟩ := Assignment.replaceName i z g
  have bodyPositive := Free.instantiate positive domain change
  obtain ⟨leftKey,leftGraph⟩ := Key.total f a (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total g' b (num 0)
  have same := Key.release wf adds step change body moved leftGraph rightGraph
  have trueOther := oldPositive (NormImages.wfAll wc)
    (Assignment.preserves ag domain change) bodyPositive
  have trueKey := (readAt rightGraph).mp trueOther
  refine ⟨leftKey,leftGraph,?_⟩
  rwa [same]

#print axioms complete
#print axioms oldPositive
#print axioms oldNegative
#print axioms fresh
#print axioms universal
end LTF.RULES.OldKeyReading
