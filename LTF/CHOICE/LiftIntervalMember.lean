import LTF.CHOICE.LiftIntervalStrong

/-! Admission of the constructed graph and the lower-bound theorem
for arbitrary sequence names. -/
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

def Allowed (g : ∀ i, F.Slot S A μ i) (z : X) :=
  ∀ (i : Sites r u) n, Reads r z i.val n →
    Ladder.Level r (g i).level (F.side i).base n ∧
    ∀ {J : (F.side i).Cond → Prop} (C : (F.side i).Context J),
      Condition C.mem (C.eval (g i).d) (C.eval (g i).k) (C.eval (g i).w) (C.eval n)

structure Admission (g : ∀ i, F.Slot S A μ i) (direct : X → Prop) : Prop where
  apart : ∀ p : P.Cond, Apart r p.val u
  regular : ∀ b, direct b → Limit r b ∧ RegularOn r P.base b ∧ RegularOn r μ b
  support : ∀ b, direct b → ∀ x : L.Cond, Ladder.Bounded r u x.val b
  names : ∀ x : L.Cond, F.Allowed g x.val
  accept : ∀ (p : P.Cond) z, Ladder.Extra r p.val u z →
    (∀ b, direct b → Ladder.Bounded r u z b) → F.Allowed g z →
    ∃ q : L.Cond, q.val = z ∧ π.down q = p

variable {g : ∀ i, F.Slot S A μ i} {direct : X → Prop} {z : X}

theorem allowed (d : F.Admission g direct) (code : W.Codes N.image)
    (B : Construction N A W.stem.val u z) : F.Allowed g z := by
  intro i n h
  refine ⟨?_,fun {_} C => B.legal C (d.apart W.stem) i.property (F.route i) (g i).params h
    ((g i).regular C)⟩
  intro v m
  obtain ⟨p,x,⟨a,_,w,⟨_,_,s,y,k,_,l,b⟩,_,_,⟨v',e,o⟩,_⟩,f⟩ :=
    ((B.join.entry (d.apart W.stem) i.property h).2 v).mp m
  obtain ⟨_,u'⟩ := (code ⟨s,k⟩ y).mp l
  obtain ⟨x',p',mx,_,q⟩ := (d.names ⟨y,u'.2.1⟩ i w b).1 v' e
  exact ⟨x,p,by rwa [(op_unique o q).1],((B.raw i.property (F.route i)).member p).mp a,f⟩

theorem bounded (d : F.Admission g direct) (code : W.Codes N.image)
    (B : Construction N A W.stem.val u z) (b : X) (m : direct b) : Ladder.Bounded r u z b := by
  obtain ⟨domain,_,supp,_,_,_⟩ := B.join
  obtain ⟨lim,rp,ri⟩ := d.regular b m
  have live : ∃ x, r x b := Classical.byContradiction (fun h => lim.2.1 (fun x e => h ⟨x,e⟩))
  obtain ⟨v,l,k⟩ := Samples.bounds S lim.1 rp ri live (d.support b m) code supp
  refine ⟨v,l,?_⟩
  intro i a h n w
  exact k i a ((supp i).mpr ⟨h,(B.join.entry (d.apart W.stem) h w).1⟩)

theorem lower (rules : F.Rules) (d : F.Admission g direct) (code : W.Codes N.image)
    (ord : Ordinal r μ) : ∃ q, π.down q = W.stem ∧
      ∀ t x, L.order.le t q → W.Select (π.down t) x → L.order.le t x := by
  obtain ⟨z,⟨B⟩⟩ := build S.toSets N A W.stem.val u
  obtain ⟨q,h,k⟩ := d.accept W.stem z (Ladder.extra (old := W.stem) S.toSets B (d.apart W.stem))
    (F.bounded d code B) (F.allowed d code B)
  subst z
  exact ⟨q,k,fun _ _ => F.strong rules g code ord B (d.apart W.stem)⟩

end Interval
#print axioms Interval.lower
end LTF.CHOICE.Lift
