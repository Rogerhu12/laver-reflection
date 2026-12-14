import LTF.RULES.LiveCollect
import LTF.RULES.SelfSaturation

/-! A persistent support can be enlarged to one persistent support
closed under self-instantiation at a whole internal prefix. The
bounded extraction preserves the closure property, then an exact
union restores every original mark at every assignment. -/
namespace LTF.RULES.Stable
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s a d c e cut : M}

def Keeps (p s a d e cut : M) :=
  ∀ c, lt c cut → (mark p c e → mark a c e) ∧ (mark s c e → mark d c e)

def SelfClosed (p s e cut : M) :=
  ∀ i y, lt (atom 4 i y) cut → mark p (atom 4 i y) e →
    Free.Forces p s y e True

private theorem propertyDef (p s e cut : M) :
    Definable₂ (fun a d => Keeps p s a d e cut ∧ SelfClosed a d e cut) := by
  unfold Definable₂ Keeps SelfClosed Free.Forces Free.Compatible Free.Laws negCode atom
  simp only [iff_true]
  repeat' first
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
  all_goals (unfold S; definable)

theorem sliceForcesBelow {P : Prop}
    (hp : Slice p cut e a) (hs : Slice s cut e d)
    (room : lt c cut) (forced : Free.Forces p s c e P) :
    Free.Forces a d c e P := by
  intro t compatible
  apply forced t
  refine ⟨compatible.1,?_⟩
  intro q low
  have small : lt q cut := lt_of_le_of_lt (lt_succ.mp low) room
  exact ⟨fun hit => (compatible.2 q low).1 ((hp q e).mpr ⟨rfl,small,hit⟩),
    fun hit => (compatible.2 q low).2 ((hs q e).mpr ⟨rfl,small,hit⟩)⟩

/-- Internal finite collection gives a fixed persistent certificate,
rather than a different saturation certificate for every challenge. -/
theorem selfSaturated
    (live : Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (cut : M) :
    ∃ r t, Live (names h) (chart selector) r t ∧
      Free.Includes p s r t ∧ SelfClosed r t e cut := by
  have every (b : M) : ∃ a d, lt a (sliceLimit cut e) ∧ lt d (sliceLimit cut e) ∧
      (Keeps p s a d e cut ∧ SelfClosed a d e cut) ∧
      ∃ r t, Free.Mask (names h) (chart selector) b r t ∧ Free.Includes a d r t := by
    obtain ⟨u,v,source,original⟩ := live (Copy.budget e cut b)
    obtain ⟨r,t,mask,extended,closed⟩ := SelfSaturation.saturate admitted source
    obtain ⟨a,lowA,positive⟩ := slice r cut e
    obtain ⟨d,lowD,negative⟩ := slice t cut e
    refine ⟨a,d,lowA,lowD,⟨?_,?_⟩,r,t,mask,slicesInclude positive negative⟩
    · intro c small
      exact ⟨fun hit => (positive c e).mpr
          ⟨rfl,small,extended.1 c e (original.1 c e hit)⟩,
        fun hit => (negative c e).mpr
          ⟨rfl,small,extended.2 c e (original.2 c e hit)⟩⟩
    · intro i y small hit
      exact sliceForcesBelow positive negative
        (lt_trans (Choice.rightSmall 4 i y) small)
        (closed i y (le_of_lt small) ((positive _ e).mp hit).2.2)
  obtain ⟨a,d,localLive,keep,closed⟩ :=
    collectLive (propertyDef p s e cut) (sliceLimit cut e) every
  obtain ⟨r,positive⟩ := Join.combine p a
  obtain ⟨t,negative⟩ := Join.combine s d
  have original : Free.Includes p s r t :=
    ⟨fun c z hit => (positive c z).mpr (.inl hit),
      fun c z hit => (negative c z).mpr (.inl hit)⟩
  have localKeep : Free.Includes a d r t :=
    ⟨fun c z hit => (positive c z).mpr (.inr hit),
      fun c z hit => (negative c z).mpr (.inr hit)⟩
  obtain ⟨u,v,joined,left,right⟩ := live.merge localLive
  have new : Live (names h) (chart selector) r t := joined.mono
    ⟨fun c z hit => ((positive c z).mp hit).elim (left.1 c z) (right.1 c z),
      fun c z hit => ((negative c z).mp hit).elim (left.2 c z) (right.2 c z)⟩
  refine ⟨r,t,new,original,?_⟩
  intro i y small hit
  have localHit : mark a (atom 4 i y) e :=
    ((positive _ e).mp hit).elim ((keep _ small).1) id
  exact (closed i y small localHit).mono localKeep

#print axioms sliceForcesBelow
#print axioms selfSaturated
end LTF.RULES.Stable
