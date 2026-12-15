import LTF.RULES.KeyTruthSound
import LTF.RULES.KeySubstitution
import LTF.RULES.EqualityCompletion

/-! All genuine internal instantiation and equality-substitution
clauses hold together in the same completion. The substitution
certificate is the original raw program, including capture checks. -/
namespace LTF.RULES.KeyTruth
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst)
open Key (Graph)
variable {M : Type} [Ops M] [IsPA M]
variable {h e x y a d q r p s cut : M}

def instCode (x a d : M) := atom 3 (atom 4 x a) d

def InstLaw (cut t : M) :=
  ∀ x y a d, lt (instCode x a d) cut → WF a → Safe x y a →
    Subst x y a d → bit t (instCode x a d)

theorem instantiate (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) e)
    (universal : Graph (num 0) e (atom 4 x a) q)
    (result : Graph (num 0) e d r)
    (yes : Truth h (num 0) (num 0) q) : Truth h (num 0) (num 0) r := by
  have leaf : Free.Leaf (atom 4 x a) := ⟨x,a,.inr (.inr rfl)⟩
  obtain ⟨b,f,wb,af,_,other,positive⟩ :=
    (truthLeaf (Key.leaf universal leaf)).mp yes
  obtain ⟨v,key,rfl,adds,body⟩ := universal.all
  obtain ⟨b,v',rfl,adds',otherBody⟩ := other.outputAll
  have moved := otherBody.changeScope (fun i => (adds' i).trans (adds i).symm)
  obtain ⟨z,read⟩ := Diagonal.existsLookup e y
  have domain := admitted y z read
  obtain ⟨e',change⟩ := Assignment.replaceName x z e
  obtain ⟨f',otherChange⟩ := Assignment.replaceName x z f
  have bodyPositive := SelfInner.instantiate af positive domain otherChange
  obtain ⟨leftKey,leftGraph⟩ := Key.total e' a (num 0)
  obtain ⟨rightKey,rightGraph⟩ := Key.total f' b (num 0)
  have common := Key.release wf adds change otherChange body moved leftGraph rightGraph
  have actual := Key.substituted wf safe sub ⟨z,read,change⟩ leftGraph result
  have trueBody := KeyTruth.positive (NormImages.wfAll wb)
    (Assignment.preserves af domain otherChange) (Key.Inside.zero (num 0) f')
    rightGraph bodyPositive
  rw [← common,actual] at trueBody
  exact trueBody

theorem instTruth (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) e)
    (graph : Graph (num 0) e (instCode x a d) q) :
    Truth h (num 0) (num 0) q := by
  obtain ⟨left,right,rfl,universal,result⟩ := graph.imp
  exact (truthImp left right).mpr
    (fun yes => instantiate wf safe sub admitted universal result yes)

theorem truthEquality {i j z w : M}
    (admitted : Assignment.Admissible (names h) e)
    (left : Lookup e i z) (right : Lookup e j w)
    (graph : Graph (num 0) e (atom 0 i j) q) :
    Truth h (num 0) (num 0) q ↔ z = w := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro different
    exact negative (RawTree.wfEqIntro i j) admitted
      (Key.Inside.zero (num 0) e) graph ((equality admitted left right).2.mpr different) yes
  · intro eq
    exact positive (RawTree.wfEqIntro i j) admitted (Key.Inside.zero (num 0) e)
      graph ((equality admitted left right).1.mpr eq)

theorem substitutionTruth (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (admitted : Assignment.Admissible (names h) e)
    (graph : Graph (num 0) e (Norm.substitution x y a d) q) :
    Truth h (num 0) (num 0) q := by
  obtain ⟨eqKey,bodyKey,rfl,eqGraph,bodyGraph⟩ := graph.imp
  obtain ⟨leftKey,rightKey,rfl,leftGraph,rightGraph⟩ := bodyGraph.imp
  apply (truthImp eqKey _).mpr
  intro trueEq
  obtain ⟨z,hz⟩ := Diagonal.existsLookup e x
  obtain ⟨w,hw⟩ := Diagonal.existsLookup e y
  have same := (truthEquality admitted hz hw eqGraph).mp trueEq
  subst w
  have relation : SubstitutionEnv.Replaces x y e e :=
    ⟨z,hw,⟨hz,fun _ _ _ old => old⟩⟩
  have common := Key.substituted wf safe sub relation leftGraph rightGraph
  apply (truthImp leftKey rightKey).mpr
  intro yes
  rwa [← common]

/-- The two whole rule families use one table, and every original
support mark and the complete self-instantiation law are retained. -/
theorem joint
    (live : SelfInner.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ t, SelfInner.Compatible p s cut e t ∧
      InstLaw cut t ∧ EqualityCompletion.Law cut t := by
  obtain ⟨t,table,reads⟩ := complete live admitted
    (Key.Inside.zero (num 0) e) cut
  refine ⟨t,table,?_,?_⟩
  · intro x y a d low wf safe sub
    obtain ⟨key,graph⟩ := Key.total e (instCode x a d) (num 0)
    have formed : WF (instCode x a d) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro x wf) (RawTree.substWF wf sub)
    exact (reads _ key low formed graph).mpr (instTruth wf safe sub admitted graph)
  · intro x y a d low wf safe sub
    obtain ⟨key,graph⟩ := Key.total e (Norm.substitution x y a d) (num 0)
    have formed : WF (Norm.substitution x y a d) :=
      RawTree.wfImpIntro (RawTree.wfEqIntro x y)
        (RawTree.wfImpIntro wf (RawTree.substWF wf sub))
    exact (reads _ key low formed graph).mpr
      (substitutionTruth wf safe sub admitted graph)

theorem positiveWitness {c : M}
    (admitted : Assignment.Admissible (names h) e)
    (yes : SelfInner.Positive (names h) (chart selector) c e) (low : lt c cut) :
    ∃ p s t, SelfInner.Live (names h) (chart selector) p s ∧
      SelfInner.Compatible p s cut e t ∧ bit t c ∧
      InstLaw cut t ∧ EqualityCompletion.Law cut t := by
  obtain ⟨p,s,live,forced⟩ := SelfInner.positiveIff.mp yes
  obtain ⟨t,table,inst,eq⟩ := joint live admitted cut
  exact ⟨p,s,t,live,table,(forced t (table.atCode low)).mpr trivial,inst,eq⟩

#print axioms instTruth
#print axioms substitutionTruth
#print axioms joint
#print axioms positiveWitness
end LTF.RULES.KeyTruth
