import LTF.RULES.DistGeneral

/-! Boolean entailment uses only internally finite compatible prefixes.
No semantic truth predicate or external compactness is used. -/
namespace LTF.RULES.DistEntails
open LTF.A.Model LTF.H6
open LTF.H6.Diagonal (atom)

variable {M : Type} [Ops M] [IsPA M]
variable {a c d e : M} {D : M → Prop} {W : Choice.Choices M}

def Entails (a c d : M) := ∀ k t, lt a k → lt c k → lt d k →
  Free.Laws k t → bit t a → bit t c → bit t d

theorem reflexive (a c : M) : Entails a c c := fun _ _ _ _ _ _ _ hc => hc

private theorem emptyCompatible {k t : M} (laws : Free.Laws k t) :
    Free.Compatible (num 0) (num 0) k (num 0) t := by
  refine ⟨laws,?_⟩
  intro c _
  exact ⟨fun hit => (not_lt_zero _ (Names.bit_lt hit)).elim,
    fun hit => (not_lt_zero _ (Names.bit_lt hit)).elim⟩

/-- Under assumption a, proving a→d is equivalent to proving d. -/
theorem peel (h : Entails a c (atom 3 a d)) : Entails a c d := by
  intro k t ha hc hd laws ba bc
  have mask : Free.Mask (fun _ : M => True) (fun _ _ _ _ => False)
      (num 0) (num 0) (num 0) := by
    intro q v hit
    exact hit.elim (fun m => (not_lt_zero _ (Names.bit_lt m)).elim)
      (fun m => (not_lt_zero _ (Names.bit_lt m)).elim)
  let K := S (add k (atom 3 a d))
  obtain ⟨u,full,keep⟩ := Free.extend mask (emptyCompatible laws) K
  have increase : lt k K := lt_succ.mpr (le_add_right _ _)
  have implication : lt (atom 3 a d) K := lt_succ.mpr (le_add_left _ _)
  have ua := (keep a ha).mp ba
  have uc := (keep c hc).mp bc
  have step := h K u (lt_trans ha increase) (lt_trans hc increase) implication full.1 ua uc
  exact (keep d hd).mpr ((full.imp implication).mp step ua)

theorem transfer (law : Entails a c d)
    (positive : Free.Positive D W c e)
    (negative : Free.Negative D W d e) : Free.Negative D W a e := by
  intro b
  obtain ⟨p,s,left,fp⟩ := positive b
  obtain ⟨u,v,right,fn⟩ := negative b
  obtain ⟨r,w,mask,l,k⟩ := Free.merge left right
  refine ⟨r,w,mask,?_⟩
  intro t compatible
  let K := S (add a (add c d))
  obtain ⟨z,full,keep⟩ := Free.extend mask compatible K
  have ha : lt a K := lt_succ.mpr (le_add_right _ _)
  have hc : lt c K := lt_succ.mpr
    (le_trans (le_add_right _ _) (le_add_left _ _))
  have hd : lt d K := lt_succ.mpr
    (le_trans (le_add_left _ _) (le_add_left _ _))
  have cz := ((fp.mono l) z (full.atCode hc)).mpr trivial
  exact iff_of_false (fun atA => ((fn.mono k) z (full.atCode hd)).mp
    (law K z ha hc hd full.1 ((keep a (lt_succ_self _)).mp atA) cz)) id

#print axioms peel
#print axioms transfer
end LTF.RULES.DistEntails
