import LTF.RULES.NormCollision
import LTF.RULES.RawPaired
import LTF.RULES.EqualitySupport

/-! One original compatible table satisfies every internally checked
equality-substitution instance whose entire formula lies in the cutoff.
The persistent source support is retained. -/
namespace LTF.RULES.EqualityCompletion
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open LTF.H6.Free
open LTF.H6.Choice (chart)
open LTF.LA2.Checker (WF Safe Subst)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]

def Law (cut t : M) :=
  ∀ x y a d, lt (Norm.substitution x y a d) cut →
    WF a → Safe x y a → Subst x y a d →
      bit t (Norm.substitution x y a d)

variable {h p s c e cut : M}

theorem nonempty (old : Stable.Live (names h) (chart selector) p s) (cut e : M) :
    ∃ r v, Stable.Live (names h) (chart selector) r v ∧ Free.Includes p s r v ∧
      ∃ w, Compatible r v cut e w ∧ Law cut w := by
  obtain ⟨negative,spec⟩ := EqualitySupport.existsSupport cut e
  have atoms : Stable.Live (names h) (chart selector) (num 0) negative :=
    EqualitySupport.live spec
  obtain ⟨r,v,live,keep,keepAtoms⟩ := old.merge atoms
  obtain ⟨k,t,w,laws,compatible,bound,reads⟩ :=
    LiveMap.sourceOnly (n := cut) (e := e) (CodeMap.normDefined (num 0) e)
      NormImages.wfDefined (CodeMap.normMorphism (num 0) e)
      (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf) live
      (fun _ _ _ leaf graph => CodeMap.normLeaf graph leaf)
      (fun _ _ _ _ _ wa wb _ _ ga gb yes no => NormImages.noOpposite wa wb ga gb yes no)
  refine ⟨r,v,live,keep,w,compatible,?_⟩
  intro x y a d small wf safe run
  have inner : lt (atom 3 a d) cut :=
    lt_trans (Choice.rightSmall 3 (atom 0 x y) (atom 3 a d)) small
  have left : lt a cut := lt_trans (Choice.leftSmall 3 a d) inner
  have right : lt d cut := lt_trans (Choice.rightSmall 3 a d) inner
  have eqSmall : lt (atom 0 x y) cut :=
    lt_trans (Choice.leftSmall 3 (atom 0 x y) (atom 3 a d)) small
  apply (compatible.imp small).mpr
  intro trueEq
  apply (compatible.imp inner).mpr
  intro trueBody
  have same := EqualitySupport.read spec (compatible.pull keepAtoms) eqSmall trueEq
  obtain ⟨a',ga⟩ := Norm.total e a (num 0)
  obtain ⟨d',gd⟩ := Norm.total e d (num 0)
  have equal := Norm.coincide (RawTree.paired wf safe run) same ga gd
  have bitAt := (reads a a' left wf ga).mp trueBody
  rw [equal] at bitAt
  exact (reads d d' right (RawTree.substWF wf run) gd).mpr bitAt

theorem table (old : Stable.Live (names h) (chart selector) p s) (cut e : M) :
    ∃ w, Compatible p s cut e w ∧ Law cut w := by
  obtain ⟨r,v,_,keep,w,compatible,law⟩ := nonempty old cut e
  exact ⟨w,compatible.pull keep,law⟩

/-- Existing original positive information survives the simultaneous
addition of all tag-6 instances below the requested internal cutoff. -/
theorem positiveWitness
    (positive : Positive (names h) (chart selector) c e) (small : lt c cut) :
    ∃ r v, Stable.Live (names h) (chart selector) r v ∧
      (∀ w, Compatible r v cut e w → bit w c) ∧
      ∃ w, Compatible r v cut e w ∧ Law cut w := by
  obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp positive
  obtain ⟨r,v,new,keep,w,compatible,law⟩ := nonempty live cut e
  exact ⟨r,v,new,fun t ht => ((forced.mono keep) t (ht.atCode small)).mpr trivial,
    w,compatible,law⟩

#print axioms nonempty
#print axioms table
#print axioms positiveWitness
end LTF.RULES.EqualityCompletion
