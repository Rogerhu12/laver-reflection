import LTF.CHOICE.LiftInjection
import LTF.CHOICE.LiftAdvance

/-! The direct-limit alternative for the image family. A nonempty
coordinate of j(p) belongs to j(θ) for some θ below the old limit.
Agreement on the θ-prefix then fixes that coordinate of every image.
If no such θ exists there is no coordinate to install. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

structure Direct (F : Ladder D tail σ j) (S : Base r) (β : X) where
  lower : Sites r β → Poset r
  upper : Sites r β → Poset r
  target : Sites r β → X
  left : ∀ θ, Projection (lower θ).order P.order
  right : ∀ θ, Projection (upper θ).order L.order
  code : Sites r β → X
  stored : ∀ θ, Stored (left θ) (code θ)
  action : X → X
  image : ∀ p, (j p).val = action p.val
  commute : ∀ θ p, ((right θ).down (j p)).val = action (((left θ).down p).val)
  direct : ∀ p : P.Cond, ∃ θ, ((left θ).down p).val = p.val
  trim : ∀ θ (q : L.Cond) i n, Reads r ((right θ).down q).val i n ↔
    r i (target θ) ∧ Reads r q.val i n
  single : ∀ (q : L.Cond) i n m, Reads r q.val i n → Reads r q.val i m → n = m
  small : ∀ θ, Counted S P (lower θ).base β


variable {F} {S : Base r} {β d : X}

theorem Direct.high (d : F.Direct S β) (h : Needed P D.image i.val) :
    ∃ θ, r i.val (d.target θ) := by
  obtain ⟨p,hp,z,n,l,k⟩ := h
  let u : P.Cond := ⟨p,hp⟩
  have m := (F.label i u n).mp ⟨z,l,k⟩
  obtain ⟨θ,b⟩ := d.direct u
  refine ⟨θ,((d.trim θ (j u) i.val n).mp ?_).1⟩
  rw [d.commute θ u,b,← d.image u]
  exact m

theorem Direct.fixed (a : F.Direct S β) {θ : Sites r β} (h : r i.val (a.target θ)) :
    Restricts D i.val (a.code θ) (a.left θ) := by
  refine ⟨a.stored θ,?_⟩
  intro p q l n m e f
  have z := (a.trim θ (j p) i.val n).mpr ⟨h,(F.label i p n).mp e⟩
  rw [a.commute θ p,l,← a.commute θ q] at z
  exact a.single (j q) _ _ _ ((a.trim θ (j q) _ _).mp z).2
    ((F.label i q m).mp f)

theorem Direct.short (a : F.Direct S β)
    (large : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
      ∀ x, r x β → C.mem (C.check S x) (C.eval d))
    (h : Needed P D.image i.val) : Nonempty (F.PrefixBound S i d) := by
  obtain ⟨θ,k⟩ := a.high (i := i) h
  refine ⟨⟨a.lower θ,a.code θ,a.left θ,a.fixed (i := i) k,?_⟩⟩
  intro H C
  exact Counted.above (a.small θ) (F.route i) C (large C)

end Ladder
#print axioms Ladder.Direct.short
end LTF.CHOICE.Lift
