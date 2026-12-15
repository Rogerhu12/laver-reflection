import LTF.CHOICE.LiftIntervalMember

/-! Closure for sequences in the projected generic extension. All
indices, sequence graphs and range conditions are internal. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {N : Network P} {W : Samples π μ} {u : X} {q t x y : L.Cond}

def Fuses (π : Projection P.order L.order) (μ : X) :=
  ∀ W : Samples π μ, ∃ q, π.down q = W.stem ∧
    ∀ t x, L.order.le t q → W.Select (π.down t) x → L.order.le t x

theorem Residual.bound (R : Residual π C S) (e : Stored π cut) (fuse : Fuses π μ)
    {f : C.Universe} (m : MapsTo C.mem f (C.check S μ) R.tail.base)
    (desc : Descending R.tail f) :
    ∃ p, C.mem p R.tail.base ∧ Lower R.tail f p := by
  obtain ⟨D,d,o,k⟩ := observed C (N := P.checkName S) (P.checkDef S) f
  obtain ⟨p,hp,b⟩ := chooseStem e R d m desc k
  let W : Samples π μ := ⟨p,cut,e,D,d,o,b⟩
  obtain ⟨q,l,a⟩ := fuse W
  have hq : H (π.down q) := by rw [l]; exact hp
  refine ⟨_,(R.domain _).mpr ⟨q,hq,rfl⟩,?_⟩
  intro i z w
  obtain ⟨j,mj,rfl⟩ := (C.checkTrace S μ i).mp (inDomain m w)
  obtain ⟨x,hx,rfl⟩ := (R.domain _).mp (m.2.2 _ _ w)
  obtain ⟨s,hs,y⟩ := (k j x.val).mp w
  obtain ⟨v,hv,c,h,t⟩ := C.gen.toFilter.three hq hx hs
  apply (R.graph q x).mpr
  refine ⟨v,hv,c,h,a _ x (π.strengthen c) ?_⟩
  rw [π.cut c]
  have u : P.order.le v W.stem := by rwa [← l]
  exact ⟨j,mj,x.property,u,⟨_,(W.store x _).mpr rfl,h⟩,o j x.val t y⟩

theorem Residual.closed (R : Residual π C S) (e : Stored π cut) {d : X}
    (ord : Ordinal r d) (fuse : ∀ μ, r μ d → Fuses π μ) :
    ∀ i, C.mem i (C.check S d) → ClosedThrough R.tail i := by
  intro i mi j mj f m desc
  have l := (C.checkOrdinal S d ord).1
  have k : C.mem j (C.check S d) := mj.elim (l i mi j) (fun a => a.symm ▸ mi)
  obtain ⟨μ,h,rfl⟩ := (C.checkTrace S d j).mp k
  exact R.bound e (fuse μ h) m desc

#print axioms Residual.closed
end LTF.CHOICE.Lift
