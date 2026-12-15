import LTF.CHOICE.LiftAction

/-! The two direct-limit equations for a lift follow from the old
support bounds and preservation of the pure restriction formula. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {Y : Type} {s : Y → Y → Prop} {I J : Y → X} {F : X → X}
  {L : Poset r} {β η : X}

namespace Action
variable (E : Action s I J F P L β η)
  {N : Network P} {tail : X} {σ : Projection P.order L.order}

def direct (A : FullLimit P β) (B : FullLimit L η) (S : Base r)
    (d : Ladder N tail σ E.image)
    (small : ∀ θ, Counted S P (A.lower θ).base β) : d.Direct S β where
  lower := A.lower
  upper θ := B.lower (E.stage θ)
  target θ := (E.stage θ).val
  left := A.cut
  right θ := B.cut (E.stage θ)
  code := A.code
  stored := A.stored
  action := F
  image _ := rfl
  commute := E.trim A B S.toSets
  direct := A.direct
  trim θ q _ _ := (B.trim (E.stage θ) q).read
  single := B.single
  small := small

theorem square {Q : Poset r} {π : Projection Q.order P.order} {φ : Q.Cond → P.Cond}
    {α : X} (S : Collapse.Sets r) (height : ∃ z, I z = α ∧ J z = β)
    (source : ∀ x : P.Cond, Stock.Trim r α x.val (π.down x).val)
    (target : ∀ y : L.Cond, Stock.Trim r β y.val (σ.down y).val)
    (low : ∀ p : Q.Cond, ∃ a, I a = p.val)
    (prior : ∀ p, (φ p).val = F p.val) : Square π σ φ E.image := by
  refine ⟨?_,E.mono⟩
  intro x
  obtain ⟨a,ha⟩ := E.source x
  obtain ⟨b,hb⟩ := low (π.down x)
  obtain ⟨z,hz,k⟩ := height
  apply Subtype.ext
  apply (target (E.image x)).unique S
  change Stock.Trim r β (F x.val) (φ (π.down x)).val
  rw [prior,← k]
  change Stock.Trim r (J z) (F x.val) (F (π.down x).val)
  rw [← ha,← hb,E.original,E.original]
  apply (Stock.trimImage E.initial E.tv).mp
  rw [hz,ha,hb]
  exact source x

end Action
#print axioms Action.direct
#print axioms Action.square
end LTF.CHOICE.Lift.Iteration
