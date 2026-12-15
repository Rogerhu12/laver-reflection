import LTF.CHOICE.LiftInternal

/-! Passage from a strong comparison of the earlier prefixes to
directedness at a single coordinate. Density is applied to the
restriction of a condition. No generic for a limit stage is inferred
from a system of its projections. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

def Prepared (σ : Projection P.order L.order) (j : P.Cond → L.Cond) (old : P.Cond) :=
  ∀ t p, P.order.le t old → P.order.le t p → P.order.Ensures t (σ.down (j p))

variable {H : (F.side i).Cond → Prop}

theorem intoFilter (C : (F.side i).Context H) (base : Prepared σ j (σ.down q))
    (comp : F.Compare q i) (m : L.order.le t q) (hit : H ((F.into i).down t))
    {p : P.Cond} (hp : (F.onto i).project H p) : H ((F.into i).down (j p)) := by
  obtain ⟨w,hw,e⟩ := hp
  obtain ⟨z,hz,zt,zw⟩ := C.gen.meet hit hw
  apply (groundSaturated C.gen C.sep).close hz
  intro u l
  have ut := (F.side i).order.trans l zt
  have a : P.order.le ((F.onto i).down u) (σ.down q) := by
    apply P.order.trans _ (σ.mono m)
    rw [← F.chain i t]
    exact (F.onto i).mono ut
  have b := P.order.trans ((F.onto i).mono ((F.side i).order.trans l zw)) e
  obtain ⟨x,d,k⟩ := base _ _ a b _ (P.order.refl _)
  have r' := (F.onto i).strengthen d
  refine ⟨_,r',F.compareAt i comp m _ ((F.side i).order.trans r' ut) p ?_ ?_⟩
  · rw [(F.onto i).cut d]
    exact P.order.trans d b
  rw [(F.onto i).cut d]
  exact k

theorem increasing (rules : F.Rules) (mono : ∀ p z, P.order.le z p → L.order.le (j z) (j p))
    (C : (F.side i).Context H) (base : Prepared σ j (σ.down q))
    (comp : F.Compare q i) (m : L.order.le t q) (hit : H ((F.into i).down t)) :
    Increasing C D (F.onto i) i.val := by
  intro p z hz zp n e x h
  have g := F.intoFilter C base comp m hit hz
  obtain ⟨u,l,k⟩ := rules.value i _ _ (mono p z zp) C g n ((F.label i p n).mp e) x h
  exact ⟨u,(F.label i z u).mpr l,k⟩

structure PrefixBound (S : Base r) (i : Sites r tail) (d : X) where
  earlier : Poset r
  cut : X
  restriction : Projection earlier.order P.order
  fixed : Restricts D i.val cut restriction
  size : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    ∃ a h, C.mem a (C.eval d) ∧ Injects C.mem h (C.check S earlier.base) a

/-- The coordinate type and size rules are required of the iteration
itself. The image family and its union do not occur in these rules. -/
structure Coordinate (S : Base r) (A : Parameters X) (i : Sites r tail) where
  d : X
  k : X
  w : X
  level : X
  params : Params A r i.val d k w
  regular : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    Regular C.mem (C.eval d)
  legal : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H) (y : L.Cond),
    H ((F.into i).down y) → ∀ n, Reads r y.val i.val n →
      Condition C.mem (C.eval d) (C.eval k) (C.eval w) (C.eval n)
  short : Needed P D.image i.val → Nonempty (F.PrefixBound S i d)

variable {S : Base r} {A : Parameters X}

theorem typed (g : F.Coordinate S A i) (C : (F.side i).Context H)
    (base : Prepared σ j (σ.down q)) (comp : F.Compare q i)
    (m : L.order.le t q) (hit : H ((F.into i).down t)) :
    ∀ v, D.Values (F.onto i) H i.val C.eval v →
      Condition C.mem (C.eval g.d) (C.eval g.k) (C.eval g.w) v := by
  rintro _ ⟨n,⟨p,hp,e⟩,rfl⟩
  exact g.legal C (j p) (F.intoFilter C base comp m hit hp) n ((F.label i p n).mp e)

end Ladder
#print axioms Ladder.intoFilter
#print axioms Ladder.increasing
#print axioms Ladder.typed
end LTF.CHOICE.Lift
