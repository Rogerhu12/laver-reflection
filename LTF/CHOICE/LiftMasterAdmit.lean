import LTF.CHOICE.LiftMasterWindow

/-! Verify the hypotheses for admitting the coordinatewise union.
Every direct cut strictly above the old prefix sees a small carrier. -/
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

variable (data : F.MasterData S)
include data

theorem higherEntry (i : Sites r v) :
    ∃ E : (F.higher limits bc w h route S im).Entry S A b.val i,
      ∀ x, Reads r levels i.val x ↔ x = E.level := by
  let j := w.site (place (c := c) h i)
  obtain ⟨ν,d,k,l,pool,row,rise,large,_⟩ := data.row j
  refine ⟨⟨d,k,l,pool,row.params,?_,?_,?_⟩,row.names⟩
  · intro H C
    exact (rise.ready C).1.1
  · intro H C y _ n m
    exact ((B.recipe.label (F.reports j) row.params row.names).mp
      (((F.rest c).good y).2.2 _ _ j.property m).2).2 C
  intro H C x m
  exact large C _ (F.subAt w (place (c := c) h i) _ m)

theorem higherAdmit
    (g : ∀ i, (F.higher limits bc w h route S im).Coordinate S A i)
    (lv : ∀ (i : Sites r v) y, Reads r levels i.val y ↔ y = (g i).level) :
    (F.higher limits bc w h route S im).Admission g (fun θ => r θ D.direct ∧ r b.val θ) := by
  refine ⟨?_,fun θ m => ⟨(limits _ m.1).1,data.smallOn (i := b) m.1 m.2⟩,?_,?_,?_⟩
  · intro p i m n e
    exact ((w i).mp ((h _).mp m).1).2 ((((F.rest b).self b.property p).read.mp e).1)
  · intro θ m x
    obtain ⟨z,k,l⟩ := ((F.rest c).good x).2.1 θ m.1
    exact ⟨z,k,fun i mi j n e => l i mi ((w i).mp ((h i).mp j).1).1 n e⟩
  · intro x i n m
    let j := w.site (place (c := c) h i)
    exact ((B.recipe.label (F.reports j) (g i).params (lv i)).mp
      (((F.rest c).good x).2.2 _ _ j.property m).2).1
  intro p z e bounds low valid
  apply F.acceptHigher limits bc w h (p := p) e bounds
  intro i m n k
  let a : Sites r v := ⟨i,m⟩
  exact (B.recipe.label (F.reports (w.site (place (c := c) h a))) (g a).params (lv a)).mpr
    ⟨low a n k,fun {_} C => valid a n k C⟩

#print axioms higherAdmit
end LTF.CHOICE.Lift.Iteration.Segment.Frame
