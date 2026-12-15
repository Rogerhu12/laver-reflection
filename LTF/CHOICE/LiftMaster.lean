import LTF.CHOICE.LiftMasterStep

/-! At the first critical cut the action fixes all lower conditions.
The argument supplies alignment of every higher condition. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

variable {φ : (F.side a).Cond → (F.side b).Cond}

theorem masterStart (ab : r a.val b.val)
    (fixed : ∀ x, (φ x).val = x.val) (q : (F.side b).Cond) :
    Aligned (F.between limits ab) φ q := by
  intro x p _ m
  apply Order.ensuresOfLe
  let H := F.starter limits
  have order := F.prefixOrder b (H.pad b x) (H.pad b (φ p))
  rw [H.cutPad,H.cutPad] at order
  have trim : Stock.Trim r a.val (φ p).val p.val := by
    rw [fixed]
    exact (F.rest a).self a.property p
  have eq : F.toFamily.cut a (H.pad b (φ p)) = p :=
    Subtype.ext ((F.trimBetween limits ab (φ p)).unique B.sets trim)
  have low := F.prefixOrder a (H.pad b x) (H.pad b (φ p))
  rw [eq] at low
  have prior := low.mp m
  apply order.mpr
  refine ⟨prior.1,?_⟩
  intro i _ G C hp n u
  by_cases k : r i.val a.val
  · exact prior.2 i k C hp n u
  have v : Reads r (φ p).val i.val n := u
  rw [fixed] at v
  exact (k ((((F.rest a).self a.property p).read.mp v).1)).elim

#print axioms masterStart
#print axioms masterStep
end LTF.CHOICE.Lift.Iteration.Segment.Frame
