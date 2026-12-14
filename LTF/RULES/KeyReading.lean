import LTF.RULES.KeyTruthRules

/-! The value-key reading has genuine Boolean laws and exact internal
substitution transport. This module proves only forward universal
evaluation; it does not assume reverse evaluation or generalization. -/
namespace LTF.RULES.KeyReading
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h c d e f i x y z a b k : M}

def Read (h c e : M) :=
  ∃ d, Key.Graph (num 0) e c d ∧ KeyTruth.Truth h (num 0) (num 0) d

theorem defined (h : M) : Definable₂ (Read h) := by
  unfold Definable₂ Read
  apply dp_ex
  apply dp_and
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var
  · apply app₄ KeyTruth.truthDefined
    · apply dt_const
    · apply dt_const
    · apply dt_const
    · apply dt_var

theorem readAt (graph : Key.Graph (num 0) e c d) :
    Read h c e ↔ KeyTruth.Truth h (num 0) (num 0) d := by
  constructor
  · rintro ⟨r,other,yes⟩
    rwa [Key.unique other graph] at yes
  · exact fun yes => ⟨d,graph,yes⟩

theorem negation (h c e : M) : Read h (negCode c) e ↔ ¬ Read h c e := by
  obtain ⟨d,graph⟩ := Key.total e (negCode c) (num 0)
  obtain ⟨r,rfl,child⟩ := graph.neg
  exact (readAt graph).trans
    ((KeyTruth.truthNeg r).trans (not_congr (readAt child).symm))

theorem implication (h a b e : M) :
    Read h (atom 3 a b) e ↔ (Read h a e → Read h b e) := by
  obtain ⟨d,graph⟩ := Key.total e (atom 3 a b) (num 0)
  obtain ⟨r,s,rfl,left,right⟩ := graph.imp
  exact (readAt graph).trans
    ((KeyTruth.truthImp r s).trans (imp_congr (readAt left).symm (readAt right).symm))

theorem innerPositive (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (source : SelfInner.Positive (names h) (chart selector) c e) : Read h c e := by
  obtain ⟨d,graph⟩ := Key.total e c (num 0)
  exact ⟨d,graph,KeyTruth.positive wf admitted (Key.Inside.zero (num 0) e) graph source⟩

theorem innerNegative (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (source : SelfInner.Negative (names h) (chart selector) c e) : ¬ Read h c e := by
  rintro ⟨d,graph,yes⟩
  exact KeyTruth.negative wf admitted (Key.Inside.zero (num 0) e) graph source yes

theorem oldPositive (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (source : Free.Positive (names h) (chart selector) c e) : Read h c e :=
  innerPositive wf admitted (SelfInner.fromPositive source)

theorem oldNegative (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (source : Free.Negative (names h) (chart selector) c e) : ¬ Read h c e :=
  innerNegative wf admitted (SelfInner.fromNegative source)

theorem equality {i j z w : M}
    (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i z) (right : Lookup e j w) :
    Read h (atom 0 i j) e ↔ z = w := by
  obtain ⟨d,graph⟩ := Key.total e (atom 0 i j) (num 0)
  exact (readAt graph).trans (KeyTruth.truthEquality admitted left right graph)

theorem membership {i j z w : M}
    (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i z) (right : Lookup e j w) :
    Read h (atom 1 i j) e ↔ Names.mem z w := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact innerNegative (RawTree.wfMemIntro i j) admitted
      ((KeyTruth.membership admitted left right).2.mpr no) yes
  · intro yes
    exact innerPositive (RawTree.wfMemIntro i j) admitted
      ((KeyTruth.membership admitted left right).1.mpr yes)

theorem substituted (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (relation : SubstitutionEnv.Replaces x y e f) :
    Read h a f ↔ Read h d e := by
  obtain ⟨r,left⟩ := Key.total f a (num 0)
  obtain ⟨s,right⟩ := Key.total e d (num 0)
  have same := Key.substituted wf safe sub relation left right
  rw [readAt left,readAt right,same]

theorem fresh (wf : WF c) (absent : Absent i c)
    (change : Assignment.Change e i z f) : Read h c e ↔ Read h c f := by
  obtain ⟨r,left⟩ := Key.total e c (num 0)
  obtain ⟨s,right⟩ := Key.total f c (num 0)
  have same := Key.absentChange wf absent change left right
  rw [readAt left,readAt right,same]

/-- A true universal is evaluated at every actual domain update.
Its positive origin may use another finite-support spelling. -/
theorem universal (wf : WF a)
    (source : Read h (atom 4 i a) e) (domain : names h z)
    (change : Assignment.Change e i z f) : Read h a f := by
  obtain ⟨key,graph,trueKey⟩ := source
  have leaf : Free.Leaf (atom 4 i a) := ⟨i,a,.inr (.inr rfl)⟩
  obtain ⟨b,g,wb,ag,_,other,positive⟩ :=
    (KeyTruth.truthLeaf (Key.leaf graph leaf)).mp trueKey
  obtain ⟨u,bodyKey,rfl,adds,body⟩ := graph.all
  obtain ⟨b,u',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun j => (adds' j).trans (adds j).symm)
  obtain ⟨g',otherChange⟩ := Assignment.replaceName i z g
  have bodyPositive := SelfInner.instantiate ag positive domain otherChange
  obtain ⟨leftKey,leftGraph⟩ := Key.total f a (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total g' b (num 0)
  have same := Key.release wf adds change otherChange body moved leftGraph rightGraph
  have yes := KeyTruth.positive (NormImages.wfAll wb)
    (Assignment.preserves ag domain otherChange) (Key.Inside.zero (num 0) g')
    rightGraph bodyPositive
  refine ⟨leftKey,leftGraph,?_⟩
  rwa [same]

theorem instantiation (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) e) :
    Read h (KeyTruth.instCode x a d) e := by
  obtain ⟨key,graph⟩ := Key.total e (KeyTruth.instCode x a d) (num 0)
  exact ⟨key,graph,KeyTruth.instTruth wf safe sub admitted graph⟩

theorem substitution (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) e) :
    Read h (Norm.substitution x y a d) e := by
  obtain ⟨key,graph⟩ := Key.total e (Norm.substitution x y a d) (num 0)
  exact ⟨key,graph,KeyTruth.substitutionTruth wf safe sub admitted graph⟩

theorem modusPonens (major : Read h (atom 3 a b) e) (minor : Read h a e) :
    Read h b e :=
  (implication h a b e).mp major minor

#print axioms defined
#print axioms substituted
#print axioms fresh
#print axioms universal
#print axioms instantiation
#print axioms substitution
#print axioms modusPonens
end LTF.RULES.KeyReading
