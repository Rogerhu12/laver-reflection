import LTF.CHOICE.LiftIntervalAgree

/-! Strong comparison of every restriction with every decision,
proved by ground induction on the failed tests. -/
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

theorem propagate (rules : F.Rules) (g : F.Slot S A μ i)
    (code : W.Codes N.image) (ord : Ordinal r μ) (comp : F.Compare W q i)
    (B : Construction N A W.stem.val u q.val) (empty : Apart r W.stem.val u)
    (l : L.order.le t q) (m : W.Select (π.down t) x) : F.Contains i t x := by
  intro J C hit n e z h
  have hp : (F.onto i).project J (π.down t) := by
    refine ⟨_,hit,?_⟩
    rw [F.chain]
    exact P.order.refl _
  have a : Needed P (N.withGate B.checked).image i.val :=
    ⟨_,(π.down t).property,x.val,n,(code (π.down t) x.val).mpr m,e⟩
  obtain ⟨v,b⟩ := (B.join.domain empty i.property).mpr a
  obtain ⟨w,d⟩ := B.packet.2.1 _ i.property
  obtain ⟨stage,test⟩ := B.record i.property (F.route i) g.params d
  have small := Samples.short S C (F.route i) code (g.large C) (rules.one i)
  have ok := Short.legal (C.base S).toSets (g.regular C) (B.rawValue C i.property (F.route i) d)
    small (F.typed C g code) (F.compatible rules C g code ord comp l hit)
  have gate := (test C).mpr ok
  have sub := B.join.contains C empty i.property stage b gate (π.down t) hp n
    ⟨x.val,(code (π.down t) _).mpr m,e⟩ z h
  exact rules.value i t q l C hit v b z sub

theorem simultaneous (rules : F.Rules) (g : ∀ i, F.Slot S A μ i)
    (code : W.Codes N.image) (ord : Ordinal r μ)
    (B : Construction N A W.stem.val u q.val) (empty : Apart r W.stem.val u) :
    ∀ i, F.Compare W q i := by
  apply (modelIndex u S.toSets.foundation).inductionOn _ (F.internal S code q)
  intro i ih t x l m
  apply rules.start i t x m.below
  intro k b
  exact F.propagate rules (g k) code ord (ih k b) B empty l m

theorem strong (rules : F.Rules) (g : ∀ i, F.Slot S A μ i)
    (code : W.Codes N.image) (ord : Ordinal r μ)
    (B : Construction N A W.stem.val u q.val) (empty : Apart r W.stem.val u)
    (l : L.order.le t q) (m : W.Select (π.down t) x) : L.order.le t x := by
  apply rules.finish _ _ m.below
  intro i
  exact F.propagate rules (g i) code ord (F.simultaneous rules g code ord B empty i)
    B empty l m

end Interval
#print axioms Interval.strong
end LTF.CHOICE.Lift
