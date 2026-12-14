import LTF.RULES.BinderGlobal
import LTF.RULES.EqualityCompletion

/-! Exact logical operations for the global extension of a finite
fixed-binder table. All checked instantiation and equality-substitution
clauses share its one reading. No reverse quantifier law is asserted. -/
namespace LTF.RULES.BinderGlobal
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
open BinderFilter (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e k t c d f g x y z w a b p s : M}

theorem defined (h i e k t : M) : Definable₂ (Read h i e k t) := by
  unfold Definable₂ Read
  apply dp_ex
  exact dp_and
    (app₄ Key.defGraph (dt_const (num 0)) (dt_var 2) (dt_var 1) (dt_var 0))
    (app₁ (truthDefined h i e k t) (dt_var 0))

theorem negation (h i e k t c f : M) :
    Read h i e k t (negCode c) f ↔ ¬ Read h i e k t c f := by
  obtain ⟨key,graph⟩ := Key.total f (negCode c) (num 0)
  obtain ⟨a,rfl,child⟩ := graph.neg
  exact (readAt graph).trans
    ((BooleanValue.truthNegative (terminalDefined h i e k t) a).trans
      (not_congr (readAt child).symm))

theorem implication (h i e k t a b f : M) :
    Read h i e k t (atom 3 a b) f ↔
      (Read h i e k t a f → Read h i e k t b f) := by
  obtain ⟨key,graph⟩ := Key.total f (atom 3 a b) (num 0)
  obtain ⟨a',b',rfl,left,right⟩ := graph.imp
  exact (readAt graph).trans
    ((BooleanValue.truthImplication (terminalDefined h i e k t) a' b').trans
      (imp_congr (readAt left).symm (readAt right).symm))

theorem oldPositive (table : Table h i e k t) (wf : WF c)
    (admitted : Assignment.Admissible (names h) f)
    (source : Free.Positive (names h) (chart selector) c f) : Read h i e k t c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact ⟨key,graph,(signs table wf admitted graph).1 source⟩

theorem oldNegative (table : Table h i e k t) (wf : WF c)
    (admitted : Assignment.Admissible (names h) f)
    (source : Free.Negative (names h) (chart selector) c f) : ¬ Read h i e k t c f := by
  rintro ⟨key,graph,yes⟩
  exact (signs table wf admitted graph).2 source yes

theorem equality (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) f)
    (left : Lookup f x z) (right : Lookup f y w) :
    Read h i e k t (atom 0 x y) f ↔ z = w := by
  have wf := RawTree.wfEqIntro x y
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact oldNegative table wf admitted ((Free.equality left right).2.mpr no) yes
  · exact fun yes =>
      oldPositive table wf admitted ((Free.equality left right).1.mpr yes)

theorem membership (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) f)
    (left : Lookup f x z) (right : Lookup f y w) :
    Read h i e k t (atom 1 x y) f ↔ Names.mem z w := by
  have wf := RawTree.wfMemIntro x y
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact oldNegative table wf admitted ((Free.membership left right).2.mpr no) yes
  · exact fun yes =>
      oldPositive table wf admitted ((Free.membership left right).1.mpr yes)

theorem substituted (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d)
    (relation : SubstitutionEnv.Replaces x y f g) :
    Read h i e k t a g ↔ Read h i e k t d f := by
  obtain ⟨r,left⟩ := Key.total g a (num 0)
  obtain ⟨s,right⟩ := Key.total f d (num 0)
  have same := Key.substituted wf safe sub relation left right
  rw [readAt left,readAt right,same]

theorem fresh (wf : WF c) (absent : Absent x c)
    (step : Assignment.Change f x z g) :
    Read h i e k t c f ↔ Read h i e k t c g := by
  obtain ⟨r,left⟩ := Key.total f c (num 0)
  obtain ⟨s,right⟩ := Key.total g c (num 0)
  have same := Key.absentChange wf absent step left right
  rw [readAt left,readAt right,same]

theorem instantiation (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) f)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) :
    Read h i e k t (KeyTruth.instCode x a d) f := by
  apply (implication h i e k t (atom 4 x a) d f).mpr
  intro yes
  obtain ⟨z,read⟩ := Diagonal.existsLookup f y
  obtain ⟨g,step⟩ := Assignment.replaceName x z f
  have body := universal table wf yes (admitted y z read) step
  exact (substituted wf safe sub ⟨z,read,step⟩).mp body

theorem substitution (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) f)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) :
    Read h i e k t (Norm.substitution x y a d) f := by
  apply (implication h i e k t (atom 0 x y) (atom 3 a d) f).mpr
  intro equal
  apply (implication h i e k t a d f).mpr
  intro yes
  obtain ⟨z,left⟩ := Diagonal.existsLookup f x
  obtain ⟨w,right⟩ := Diagonal.existsLookup f y
  have same := (equality table admitted left right).mp equal
  have other : Lookup f y z := same.symm ▸ right
  exact (substituted wf safe sub
    (show SubstitutionEnv.Replaces x y f f from
      ⟨z,other,⟨left,fun _ _ _ hit => hit⟩⟩)).mp yes

theorem modusPonens
    (major : Read h i e k t (atom 3 a b) f)
    (minor : Read h i e k t a f) : Read h i e k t b f :=
  (implication h i e k t a b f).mp major minor

/-- Both entire raw rule families hold in each actual completion
of this same global reading, at any admitted source assignment. -/
theorem joint (table : Table h i e k t)
    (old : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) f) (cut : M) :
    ∃ v, Free.Compatible p s cut f v ∧
      KeyTruth.InstLaw cut v ∧ EqualityCompletion.Law cut v := by
  obtain ⟨v,complete,reads⟩ := completeSource table old admitted cut
  refine ⟨v,complete,?_,?_⟩
  · intro x y a d low wf safe sub
    obtain ⟨key,graph,yes⟩ := instantiation table admitted wf safe sub
    have formed : WF (KeyTruth.instCode x a d) :=
      RawTree.wfImpIntro (RawTree.wfAllIntro x wf) (RawTree.substWF wf sub)
    exact (reads _ key low formed graph).mpr yes
  · intro x y a d low wf safe sub
    obtain ⟨key,graph,yes⟩ := substitution table admitted wf safe sub
    have formed : WF (Norm.substitution x y a d) :=
      RawTree.wfImpIntro (RawTree.wfEqIntro x y)
        (RawTree.wfImpIntro wf (RawTree.substWF wf sub))
    exact (reads _ key low formed graph).mpr yes

#print axioms defined
#print axioms equality
#print axioms membership
#print axioms substituted
#print axioms fresh
#print axioms instantiation
#print axioms substitution
#print axioms joint
end LTF.RULES.BinderGlobal
