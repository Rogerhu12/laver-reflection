import LTF.CHOICE.LiftMasterLimit

/-! Restrict the simultaneous projections to the half-open interval
between two intermediate cuts of the original frame. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u v ν d k l pool : X}
  {B : Segment D A levels f t L} {N : Network P}
  {a b c i j : Sites r D.tail}
  (F : B.Frame N s) (limits : ∀ θ, r θ D.direct → Limit r θ)

variable (bc : r b.val c.val) (w : Window b u)
  (h : ∀ i, r i v ↔ r i u ∧ r i c.val)
  {M : Network (F.side b)}
  (route : ∀ i : Sites r u, Route M i.val (F.previous limits w i))
  (S : Base r)
  {φ : (F.side b).Cond → (F.side c).Cond}
  (im : ∀ (p : (F.side b).Cond) y, Reads r M.image p.val y ↔ (φ p).val = y)

def place (h : ∀ i, r i v ↔ r i u ∧ r i c.val) (i : Sites r v) : Sites r u := ⟨i.val,((h _).mp i.property).1⟩

noncomputable def higher (w : Window b u) (h : ∀ i, r i v ↔ r i u ∧ r i c.val)
    (route : ∀ i : Sites r u, Route M i.val (F.previous limits w i))
    (S : Base r) (im : ∀ (p : (F.side b).Cond) y, Reads r M.image p.val y ↔ (φ p).val = y) :
    Ladder M v (F.between limits bc) φ where
  side i := F.side (w.site (place (c := c) h i))
  into i := F.between limits (a := w.site (place (c := c) h i)) (b := c) ((h _).mp i.property).2
  onto i := F.previous limits w (place (c := c) h i)
  chain i x := F.previousChain limits w (place (c := c) h i) (F.padAt limits c x)
  route i := route (place (c := c) h i)
  bottom := Classical.choose (F.betweenStored limits bc)
  store := Classical.choose_spec (F.betweenStored limits bc)
  cuts := Classical.choose (F.toFamily.cutTable S)
  trim i x := Classical.choose_spec (F.toFamily.cutTable S) (w.site (place (c := c) h i)) (F.padAt limits c x)
  image := im

theorem higherRules : (F.higher limits bc w h route S im).Rules where
  value := by
    intro i x y l H C
    exact ((F.orderRead (F.padAt limits c x) (F.padAt limits c y)).mp
      (F.padOrder limits (b := c) (x := x) (y := y) l)).2 (w.site (place (c := c) h i)) C
  start := by
    intro i x y l d
    have prior := (F.prefixOrder b (F.padAt limits c x) (F.padAt limits c y)).mp l
    apply (F.prefixOrder (w.site (place (c := c) h i)) (F.padAt limits c x) (F.padAt limits c y)).mpr
    refine ⟨prior.1,?_⟩
    intro j m H C
    by_cases p : r j.val b.val
    · exact prior.2 j p C
    have q := F.ord.2.1 _ (F.all _ c.property) _ ((h _).mp i.property).2 j.val m
    exact d ⟨j.val,(h _).mpr ⟨(w _).mpr ⟨j.property,p⟩,q⟩⟩ m C
  finish := by
    intro x y l d
    have prior := (F.prefixOrder b (F.padAt limits c x) (F.padAt limits c y)).mp l
    let k := F.starter limits
    have order := F.prefixOrder c (k.pad c x) (k.pad c y)
    rw [k.cutPad,k.cutPad] at order
    apply order.mpr
    refine ⟨prior.1,?_⟩
    intro j m H C
    by_cases p : r j.val b.val
    · exact prior.2 j p C
    exact d ⟨j.val,(h _).mpr ⟨(w _).mpr ⟨j.property,p⟩,m⟩⟩ C

#print axioms higherRules
end LTF.CHOICE.Lift.Iteration.Segment.Frame
