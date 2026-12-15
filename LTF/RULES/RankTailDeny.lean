import LTF.RULES.RankTailLocalize

/-! A persistent negative parent has a witness in one fixed internally
finite selector range. Finite persistence fixes that witness before
local source slices extract its strict lower persistent certificate. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart Next)
open Tower (names selector)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r i a e p s b k x : M}

def NegativeStage (h r i a e x b : M) :=
  names h x ∧ chart selector i a e x ∧
    ∃ f, Next e i x f ∧ ∃ u v, Mask h b u v ∧ RankPersistent.Closed r u v ∧
      LocalForces u v a f False

theorem negativeStageDefined (h r i a e : M) :
    Definable₂ (NegativeStage h r i a e) := by
  unfold Definable₂ NegativeStage
  repeat' first
    | apply maskDef h
    | apply app₂ (closedDefined r)
    | apply localFalseDef
    | apply nextDef
    | apply selectorDef
    | apply app₁ (Tower.defined h)
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex

theorem NegativeStage.lower (source : NegativeStage h r i a e x b)
    (small : le k b) : NegativeStage h r i a e x k := by
  obtain ⟨domain,selected,f,next,u,v,mask,closed,forced⟩ := source
  exact ⟨domain,selected,f,next,u,v,weakenBound mask small,closed,forced⟩

theorem negativeBody (source : Live h p s)
    (negative : mark s (atom 4 i a) e) (rank : Degree (atom 4 i a) r) :
    ∃ x, names h x ∧ chart selector i a e x ∧
      ∃ f, Next e i x f ∧ ∃ u v, RankedLive h r u v ∧ LocalForces u v a f False := by
  let limit := Tower.lim (S (S (add e a)))
  have finite (b : M) : ∃ x, lt x limit ∧ NegativeStage h r i a e x b := by
    obtain ⟨u,v,mask,keep⟩ := source b
    have hit := keep.2 _ _ negative
    obtain ⟨x,domain,selected,f,next,left,right,positiveSlice,negativeSlice,forced⟩ :=
      ((mask (atom 4 i a) e (.inr hit)).2.2.2 i a r rfl rank).2 hit
    exact ⟨x,((Tower.eligible i a e x).mp selected).1,domain,selected,
      f,next,left,right,mask.clip positiveSlice negativeSlice,
      RankPersistent.closed positiveSlice negativeSlice,forced⟩
  obtain ⟨x,_,persistent⟩ := Choice.persistent (negativeStageDefined h r i a e)
    (fun _ _ _ small stage => stage.lower small) limit finite
  obtain ⟨domain,selected,f,next,_⟩ := persistent (num 0)
  have every (b : M) : ∃ u v, Mask h b u v ∧ RankPersistent.Closed r u v ∧
      LocalForces u v a f False := by
    obtain ⟨_,_,g,step,u,v,mask,closed,forced⟩ := persistent b
    have same : g = f := Choice.nextUnique step next
    subst g
    exact ⟨u,v,mask,closed,forced⟩
  obtain ⟨u,v,live,forced⟩ := extractFalse every
  exact ⟨x,domain,selected,f,next,u,v,live,forced⟩

#print axioms negativeStageDefined
#print axioms negativeBody
end LTF.RULES.RankTail
