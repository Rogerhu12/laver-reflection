import LTF.CHOICE.LiftIntervalHit

/-! Comparisons of selected conditions imply compatibility of all
evaluated coordinate values, including at the first coordinate. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {N : Network P} {W : Samples π μ} {u : X} {q t x y : L.Cond}
namespace Interval
variable (F : Interval N u π) {i : Sites r u} {A : Parameters X}
variable {J : (F.side i).Cond → Prop}

theorem agree (rules : F.Rules) (C : (F.side i).Context J) (g : F.Slot S A μ i)
    (hit : J ((F.into i).down x)) (order : π.Quot ((F.onto i).project J) x y)
    {n m : X} (a : Reads r x.val i.val n) (b : Reads r y.val i.val m) :
    Compatible C.mem (C.eval n) (C.eval m) := by
  intro z w v l k
  obtain ⟨u,h,e⟩ := F.covers rules C hit order b k
  rw [rules.one i x u n h a] at e
  exact (g.legal C x n a).one _ _ _ l e

theorem compatible (rules : F.Rules) (C : (F.side i).Context J) (g : F.Slot S A μ i)
    (code : W.Codes N.image) (ord : Ordinal r μ) (comp : F.Compare W q i)
    (l : L.order.le t q) (hit : J ((F.into i).down t)) :
    ∀ a b, N.Values (F.onto i) J i.val C.eval a → N.Values (F.onto i) J i.val C.eval b →
      Compatible C.mem a b := by
  rintro _ _ ⟨n,⟨p,hp,x,e,a⟩,rfl⟩ ⟨m,⟨s,hs,y,k,b⟩,rfl⟩
  obtain ⟨j,u⟩ := (code p x).mp e
  obtain ⟨j',v⟩ := (code s y).mp k
  let X₁ : L.Cond := ⟨x,u.2.1⟩
  let X₂ : L.Cond := ⟨y,v.2.1⟩
  have a' : W.Select p X₁ := ⟨j,u⟩
  have b' : W.Select s X₂ := ⟨j',v⟩
  obtain ⟨cut,h⟩ := (F.route i).stored S.toSets
  have gen := groundProject C.gen S.sep h
  rcases Samples.linear S gen ord a' b' hp hs with d|d
  · have r' := F.agree rules C g (F.selected C comp l hit b' hs) d b a
    exact fun z w t l' m' => (r' z t w m' l').symm
  exact F.agree rules C g (F.selected C comp l hit a' hp) d a b

theorem typed (C : (F.side i).Context J) (g : F.Slot S A μ i)
    (code : W.Codes N.image) : ∀ z, N.Values (F.onto i) J i.val C.eval z →
      Condition C.mem (C.eval g.d) (C.eval g.k) (C.eval g.w) z := by
  rintro _ ⟨n,⟨p,_,x,e,a⟩,rfl⟩
  obtain ⟨_,u⟩ := (code p x).mp e
  exact g.legal C ⟨x,u.2.1⟩ n a

end Interval
#print axioms Interval.compatible
end LTF.CHOICE.Lift
