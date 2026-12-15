import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSamples

/-! Comparability at a common coordinate is derived by meeting a
ground set below every condition of the projected filter. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}

namespace Samples
variable {W : Samples π μ} {s t : P.Cond} {x y : L.Cond} {i j : X}

theorem compare (S : Base r) (h : P.Ground H)
    (a : W.mark i s.val x.val) (b : W.mark j t.val y.val)
    (hs : H s) (ht : H t) (l : r i j) : π.Quot H y x := by
  have dp : TypedPure r id (fun q => Witness P L W.cut q y.val x.val) :=
    witnessFormula P L W.cut .root (.param _) (.param _)
  obtain ⟨z,m⟩ := S.sep _ dp P.base
  have hit : ∃ q, H q ∧ Witness P L W.cut q.val y.val x.val := by
    apply groundHit S.toSets h
    · exact ⟨z,fun q => (m q.val).trans (and_iff_right q.property)⟩
    intro p hp
    obtain ⟨u,_,k,v,w⟩ := h.toFilter.three hp hs ht
    have a' := smaller (x := x) a v
    have b' := smaller (x := y) b w
    obtain ⟨q,⟨mq,d⟩,e⟩ := (W.decide u a'.2.2.1 i _ a'.1 a'.2.1 a'.2.2.2.2).2
      j _ b'.1 b'.2.1 b'.2.2.2.2 l
    exact ⟨⟨q,mq⟩,P.order.trans (show P.order.le ⟨q,mq⟩ u from d) k,e⟩
  obtain ⟨q,hq,e⟩ := hit
  exact ⟨q,hq,(witnessIff W.store q y x).mp e⟩

theorem same (h : Filter P.order H) (a : W.mark i s.val x.val) (b : W.mark i t.val y.val)
    (hs : H s) (ht : H t) : x = y := by
  obtain ⟨u,_,m,n⟩ := h.meet hs ht
  exact Subtype.ext (unique (s := u) (smaller (x := x) a m) (smaller (x := y) b n))

theorem linear (S : Base r) (h : P.Ground H) (ord : Ordinal r μ)
    (a : W.Select s x) (b : W.Select t y) (hs : H s) (ht : H t) :
    π.Quot H y x ∨ π.Quot H x y := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  rcases ord.2.2 i j u.1 v.1 with e|e|e
  · subst j
    have z : x = y := same h.toFilter u v hs ht
    subst y
    exact .inl (π.quotOfLe (h.up (down (x := x) u) hs) (L.order.refl _))
  · exact .inl (compare S h u v hs ht e)
  exact .inr (compare S h v u ht hs e)

end Samples
#print axioms Samples.linear
end LTF.CHOICE.Lift
