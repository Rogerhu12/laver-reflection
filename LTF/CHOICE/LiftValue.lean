import LTF.CHOICE.LiftAssembly
import LTF.CHOICE.LiftGeneric
import LTF.CHOICE.Values

/-! The canonical coordinate has exactly the intended union value in
the extension. A filter meets only three conditions at a time, even
when the family of contributing names has no external enumeration. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}

variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q : X} {H : Q.Cond → Prop}

def Network.Contributes (D : Network P) (π : Projection P.order Q.order)
    (H : Q.Cond → Prop) (i n : X) :=
  ∃ y : P.Cond, π.project H y ∧ ∃ z, Reads r D.image y.val z ∧ Reads r z i n

def Network.On (D : Network P) (H : Q.Cond → Prop) (i : X) :=
  ∃ p, H p ∧ Reads r D.gate i p.val

theorem Assembled.value (a : Assembled D old tail q) (s : Rows r)
    (empty : Apart r old tail) (l : r i tail) (b : Stage D i π)
    (m : Reads r q i v) (h : Filter Q.order H) (x : X) :
    Q.Member H x v ↔ D.On H i ∧
      ∃ n, D.Contributes π H i n ∧ Q.Member H x n := by
  constructor
  · rintro ⟨p,hp,t,e,f⟩
    obtain ⟨g,n,⟨y,z,hy,py,im,tz⟩,k⟩ := (a.decode s empty l b m p t).mp e
    exact ⟨⟨p,hp,g⟩,n,⟨⟨y,hy⟩,⟨p,hp,py⟩,z,im,tz⟩,p,hp,t,k,f⟩
  rintro ⟨⟨p,hp,g⟩,n,⟨y,⟨u,hu,uy⟩,z,im,tz⟩,w,hw,t,k,f⟩
  obtain ⟨o,ho,op,ou,ow⟩ := h.three hp hu hw
  refine ⟨o,ho,t,(a.decode s empty l b m o t).mpr ?_,f⟩
  exact ⟨b.gate p o op g,n,⟨y.val,z,y.property,P.order.trans (π.mono ou) uy,im,tz⟩,
    k.mono w.property ⟨o.property,ow⟩⟩

/-- A presentation of the extension may have many names for one value. -/
structure Evaluates (Q : Poset r) (H : Q.Cond → Prop) {W : Type}
    (mem : W → W → Prop) (val : X → W) : Prop where
  cover : ∀ x, ∃ n, val n = x
  reads : ∀ x y, mem (val x) (val y) ↔ Q.Member H x y

def Network.Values (D : Network P) (π : Projection P.order Q.order)
    (H : Q.Cond → Prop) (i : X) {W : Type} (val : X → W) (z : W) :=
  ∃ n, D.Contributes π H i n ∧ val n = z

theorem Assembled.evaluated {W : Type} {mem : W → W → Prop} {val : X → W}
    (a : Assembled D old tail q) (s : Rows r)
    (empty : Apart r old tail) (l : r i tail) (b : Stage D i π)
    (m : Reads r q i v) (h : Filter Q.order H) (ev : Evaluates Q H mem val)
    (x : W) :
    mem x (val v) ↔ D.On H i ∧
      ∃ z, D.Values π H i val z ∧ mem x z := by
  obtain ⟨u,rfl⟩ := ev.cover x
  rw [ev.reads,a.value s empty l b m h]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨n,k,f⟩
    exact ⟨val n,⟨n,k,rfl⟩,(ev.reads _ _).mpr f⟩
  rintro ⟨z,⟨n,k,rfl⟩,f⟩
  exact ⟨n,k,(ev.reads _ _).mp f⟩

#print axioms Assembled.evaluated
end LTF.CHOICE.Lift
