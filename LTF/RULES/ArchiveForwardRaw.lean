import LTF.RULES.KeyArchiveSafety

/-! The finite archive reading has genuine Boolean operations and
actual substitution transport. Its forward universal law uses only
the recorded heads' real body updates and old positive origins.
No converse universal law or identification with H6 Good is made. -/
namespace LTF.RULES.KeyArchive
open LTF.A.Model LTF.H6
open Diagonal (Lookup atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive c d f g a b x y z w j : M}

def Forward (h e archive : M) :=
  ∀ j a, bit archive (atom 4 j a) → WF a →
    ∀ z, names h z → ∀ f, Assignment.Change e j z f → Read h e archive a f

theorem forwardDefined (h e : M) : Definable (Forward h e) := by
  unfold Definable Forward
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact dp_bit (dt_var 2)
      (dt_pair (dt_const (num 4))
        (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))
  apply dp_imp
  · exact app₁ NormImages.wfDefined (dt_var 0)
  apply dp_all
  apply dp_imp
  · exact app₁ (Tower.defined h) (dt_var 0)
  apply dp_all
  apply dp_imp
  · unfold Assignment.Change
    apply dp_and
    · exact Assignment.dpLookup (dt_var 0) (dt_var 3) (dt_var 1)
    apply dp_all
    apply dp_imp
    · exact dp_not (dp_eq (dt_var 0) (dt_var 4))
    apply dp_all
    exact dp_imp
      (Assignment.dpLookup (dt_const e) (dt_var 1) (dt_var 0))
      (Assignment.dpLookup (dt_var 2) (dt_var 1) (dt_var 0))
  exact app₄ (R := fun archive c f (_ : M) => Read h e archive c f) (readUniform h e)
    (dt_var 4) (dt_var 2) (dt_var 0) (dt_const (num 0))

theorem emptyForward (h e : M) : Forward h e (num 0 : M) :=
  fun _ _ hit => (not_lt_zero _ (Names.bit_lt hit)).elim

theorem negation (h e archive c f : M) :
    Read h e archive (negCode c) f ↔ ¬ Read h e archive c f := by
  obtain ⟨key,graph⟩ := Key.total f (negCode c) (num 0)
  obtain ⟨q,rfl,child⟩ := graph.neg
  exact (readAt graph).trans
    ((BooleanValue.truthNegative (terminalDefined h e archive) q).trans
      (not_congr (readAt child).symm))

theorem implication (h e archive a b f : M) :
    Read h e archive (atom 3 a b) f ↔
      (Read h e archive a f → Read h e archive b f) := by
  obtain ⟨key,graph⟩ := Key.total f (atom 3 a b) (num 0)
  obtain ⟨p,q,rfl,left,right⟩ := graph.imp
  exact (readAt graph).trans
    ((BooleanValue.truthImplication (terminalDefined h e archive) p q).trans
      (imp_congr (readAt left).symm (readAt right).symm))

theorem oldPositive (safe : NoNegative h e archive) (wf : WF c)
    (admitted : Assignment.Admissible (names h) f)
    (positive : Free.Positive (names h) (chart selector) c f) :
    Read h e archive c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact ⟨key,graph,(signs safe wf admitted graph).1 positive⟩

theorem oldNegative (safe : NoNegative h e archive) (wf : WF c)
    (admitted : Assignment.Admissible (names h) f)
    (negative : Free.Negative (names h) (chart selector) c f) :
    ¬ Read h e archive c f := by
  rintro ⟨key,graph,yes⟩
  exact (signs safe wf admitted graph).2 negative yes

theorem correct (safe : NoNegative h e archive) (wf : WF c)
    (admitted : Assignment.Admissible (names h) f) :
    (Free.Positive (names h) (chart selector) c f → Read h e archive c f) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Read h e archive c f) :=
  ⟨oldPositive safe wf admitted,oldNegative safe wf admitted⟩

theorem equality (safe : NoNegative h e archive)
    (admitted : Assignment.Admissible (names h) f)
    (left : Lookup f x z) (right : Lookup f y w) :
    Read h e archive (atom 0 x y) f ↔ z = w := by
  have wf := RawTree.wfEqIntro x y
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact oldNegative safe wf admitted ((Free.equality left right).2.mpr no) yes
  · exact fun yes => oldPositive safe wf admitted ((Free.equality left right).1.mpr yes)

theorem membership (safe : NoNegative h e archive)
    (admitted : Assignment.Admissible (names h) f)
    (left : Lookup f x z) (right : Lookup f y w) :
    Read h e archive (atom 1 x y) f ↔ Names.mem z w := by
  have wf := RawTree.wfMemIntro x y
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact oldNegative safe wf admitted ((Free.membership left right).2.mpr no) yes
  · exact fun yes => oldPositive safe wf admitted ((Free.membership left right).1.mpr yes)

theorem substituted (wf : WF a) (safe : Safe x y a) (run : Subst x y a d)
    (relation : SubstitutionEnv.Replaces x y f g) :
    Read h e archive a g ↔ Read h e archive d f := by
  obtain ⟨p,left⟩ := Key.total g a (num 0)
  obtain ⟨q,right⟩ := Key.total f d (num 0)
  have same := Key.substituted wf safe run relation left right
  rw [readAt left,readAt right,same]

theorem fresh (wf : WF c) (absent : Absent x c)
    (step : Assignment.Change f x z g) :
    Read h e archive c f ↔ Read h e archive c g := by
  obtain ⟨p,left⟩ := Key.total f c (num 0)
  obtain ⟨q,right⟩ := Key.total g c (num 0)
  have same := Key.absentChange wf absent step left right
  rw [readAt left,readAt right,same]

/-- Every true WF universal has a true body at each actual domain
update, at arbitrary query assignments. The archive itself is finite;
the assignments and domain witnesses are not restricted to a table. -/
theorem universal (safe : NoNegative h e archive) (forward : Forward h e archive)
    (wf : WF a) (source : Read h e archive (atom 4 j a) f)
    (domain : names h z) (step : Assignment.Change f j z g) :
    Read h e archive a g := by
  obtain ⟨key,graph,yes⟩ := source
  have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
  rcases (truthLeaf (Key.leaf graph leaf)).mp yes with origin | image
  · obtain ⟨c,v,wc,admitted,other,positive⟩ := origin
    obtain ⟨scope,bodyKey,rfl,adds,body⟩ := graph.all
    obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
    have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
    obtain ⟨v',change⟩ := Assignment.replaceName j z v
    have positiveBody := Free.instantiate positive domain change
    obtain ⟨p,leftGraph⟩ := Key.total g a (num 0)
    obtain ⟨q,rightGraph⟩ := Key.total v' b (num 0)
    have same := Key.release wf adds step change body moved leftGraph rightGraph
    have trueBody := (signs safe (NormImages.wfAll wc)
      (Assignment.preserves admitted domain change) rightGraph).1 positiveBody
    exact ⟨p,leftGraph,same.symm ▸ trueBody⟩
  · obtain ⟨c,hit,wc,other⟩ := image
    obtain ⟨scope,bodyKey,rfl,adds,body⟩ := graph.all
    obtain ⟨b,scope',rfl,adds',otherBody⟩ := other.outputAll
    have moved := otherBody.changeScope (fun q => (adds' q).trans (adds q).symm)
    obtain ⟨v,change⟩ := Assignment.replaceName j z e
    obtain ⟨q,rightGraph,trueBody⟩ := forward j b hit (NormImages.wfAll wc) z domain v change
    obtain ⟨p,leftGraph⟩ := Key.total g a (num 0)
    have same := Key.release wf adds step change body moved leftGraph rightGraph
    exact ⟨p,leftGraph,same.symm ▸ trueBody⟩

#print axioms forwardDefined
#print axioms correct
#print axioms equality
#print axioms substituted
#print axioms fresh
#print axioms universal
end LTF.RULES.KeyArchive
