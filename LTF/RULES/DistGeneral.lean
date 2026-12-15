import LTF.RULES.DistFresh
import LTF.RULES.DistConstraints

/-! Every raw distribution instance with its actual WF and Absent
premises avoids persistent falsity. Enlarging the source challenge
therefore gives inhabited constrained completions preserving every
old positive query. The original Free interpretation is unchanged. -/
namespace LTF.RULES.DistGeneral
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)
open Tower (names selector)
open Choice (chart)
open LTF.LA2.Checker (WF Absent)

variable {M : Type} [Ops M] [IsPA M]
variable {D : M → Prop} {W : Choice.Choices M}
variable {h i a d e q : M}

def code (i a d : M) := atom 3 (atom 4 i (atom 3 a d)) (atom 3 a (atom 4 i d))

theorem tollens
    (yes : Free.Positive D W (atom 3 a d) e)
    (no : Free.Negative D W d e) : Free.Negative D W a e := by
  intro b
  obtain ⟨p,s,left,fp⟩ := yes b
  obtain ⟨u,v,right,fn⟩ := no b
  obtain ⟨r,t,mask,l,k⟩ := Free.merge left right
  refine ⟨r,t,mask,?_⟩
  intro w compatible
  obtain ⟨z,full,keep⟩ := Free.extend mask compatible (S (atom 3 a d))
  have lower : lt d (S (atom 3 a d)) :=
    lt_trans (Choice.rightSmall 3 a d) (lt_succ_self _)
  exact iff_of_false (fun ha =>
    ((fn.mono k) z (full.atCode lower)).mp
      ((full.imp (lt_succ_self _)).mp (((fp.mono l) z full).mpr trivial)
        ((keep a (lt_succ_self _)).mp ha))) id

theorem nonnegative (wf : WF a) (fresh : Absent i a) :
    ¬ Free.Negative (names h) (chart selector) (code i a d) e := by
  intro negative
  have outer := Free.sides negative
  have inner := Free.sides outer.2
  obtain ⟨z,dz,_,v,next,bad⟩ := Free.selectorCounter inner.2
  have implication := Free.positiveInstance outer.1 dz next
  exact DistFresh.crossChange wf fresh next.1 inner.1 (tollens implication bad)

theorem completeLater (wf : WF a) (fresh : Absent i a) :
    ∃ bound, ∀ b, le bound b → ∀ p s,
      Free.Mask (names h) (chart selector) b p s →
      ∃ t, DistConstraints.Compatible p s q e (code i a d) t :=
  DistConstraints.completeLater (nonnegative wf fresh)

theorem preserve (wf : WF a) (fresh : Absent i a)
    (positive : Free.Positive (names h) (chart selector) q e) :
    ∀ b, ∃ p s, Free.Mask (names h) (chart selector) b p s ∧
      (∃ t, DistConstraints.Compatible p s q e (code i a d) t) ∧
      ∀ t, DistConstraints.Compatible p s q e (code i a d) t → bit t q :=
  DistConstraints.preserve (nonnegative wf fresh) positive

#print axioms tollens
#print axioms nonnegative
#print axioms completeLater
#print axioms preserve
end LTF.RULES.DistGeneral
