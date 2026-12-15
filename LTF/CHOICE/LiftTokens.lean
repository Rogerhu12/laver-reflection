import LTF.CHOICE.Scope
import LTF.CHOICE.LiftBuilt
import LTF.CHOICE.Check

/-! Replace the extension-side indexing relation by a ground graph
of restrictions. Collection bounds the canonical check names without
a wellordering of the prefix forcing. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q T : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q d k w cut : X} {A : Parameters X} {H : Q.Cond → Prop}

structure Restricts (D : Network P) (i cut : X) (ρ : Projection T.order P.order) : Prop where
  graph : ∀ p : P.Cond, ∀ x, Reads r cut p.val x ↔ (ρ.down p).val = x
  fixed : ∀ p q : P.Cond, ρ.down p = ρ.down q → ∀ n m, D.Label i p n → D.Label i q m → n = m

variable {ρ : Projection T.order P.order}

theorem Restricts.tokens (a : Restricts D i cut ρ) (S : Base r) (Q : Poset r) :
    ∃ token, ∀ {H : Q.Cond → Prop} (C : Q.Context H),
      Captures C D i token (C.check S T.base) := by
  obtain ⟨u,h⟩ := S.collect (fun x y => Q.checkName S x = y) (Q.checkDef S) T.base
  let F := fun p y => ∃ x, Reads r cut p x ∧ Q.checkName S x = y
  have dp : Formula r F := by
    intro Δ instScope p y hp hy
    unfold F
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param cut) (.wk hp) .top) (Q.checkDef S .top (.wk hy))
  obtain ⟨token,_,m⟩ := S.toSets.pack (P := F) dp P.base u
  have eq (p : P.Cond) (y : X) (e : Reads r token p.val y) :
      Q.checkName S (ρ.down p).val = y := by
    obtain ⟨_,_,x,t,d⟩ := (m _ _).mp e
    rw [(a.graph p x).mp t]
    exact d
  refine ⟨token,?_⟩
  intro H C
  constructor
  · intro p
    obtain ⟨y,hy,k⟩ := h _ (ρ.down p).property ⟨_,rfl⟩
    refine ⟨y,(m _ _).mpr ⟨p.property,hy,_,(a.graph p _).mpr rfl,k⟩,?_⟩
    rw [← k]
    exact ((C.initial S).edge _ _).mp (ρ.down p).property
  intro p q x y n m' l k g v w
  rw [← eq p x l,← eq q y k] at g
  exact a.fixed p q (Subtype.ext (C.checkInject S _ _ g)) n m' v w

theorem Construction.containsPrefix (B : Construction D A old tail q) (C : Q.Context H)
    {j h : C.Universe} (empty : Apart r old tail) (l : r i tail) (a : Route D i π)
    (params : Params A r i d k w) (m : Reads r q i v)
    (reg : Regular C.mem (C.eval d)) (inc : Increasing C D π i)
    (typed : ∀ t, D.Values π H i C.eval t → Condition C.mem (C.eval d) (C.eval k) (C.eval w) t)
    (S : Base r) (prefixData : Restricts D i cut ρ)
    (low : C.mem j (C.eval d)) (inj : Injects C.mem h (C.check S T.base) j)
    (p : P.Cond) (hp : π.project H p) (y : X) (e : D.Label i p y) :
    ∀ z, C.mem z (C.eval y) → C.mem z (C.eval v) := by
  obtain ⟨_,c⟩ := prefixData.tokens S Q
  exact B.containsAt C empty l a params m (Poset.sets C S.toSets) reg inc typed
    S.toSets (c C) low inj p hp y e

#print axioms Restricts.tokens
#print axioms Construction.containsPrefix
end LTF.CHOICE.Lift
