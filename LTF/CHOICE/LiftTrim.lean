import LTF.CHOICE.Scope
import LTF.CHOICE.LiftDomain

/-! Trimming a condition to an initial segment is a separation of
its graph. At a missing coordinate we use one fixed empty name. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

def Trim (r : X → X → Prop) (i x y : X) :=
  ∀ z, r z y ↔ r z x ∧ ∃ k n, r k i ∧ OP r k n z

theorem trimFormula (r : X → X → Prop) : Formula₃ r (Trim r) := by
  intro Δ instScope i x y hi hx hy
  unfold Trim
  apply TypedPure.all
  apply TypedPure.iff' (.mem .top (.wk hy))
  apply TypedPure.both (.mem .top (.wk hx))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk (.wk hi))))
    (TypedPure.op (.wk .top) .top (.wk (.wk .top)))

theorem trim (S : Sets r) (i x : X) : ∃ y, Trim r i x y := by
  have h : TypedPure r id (fun z => ∃ k n, r k i ∧ OP r k n z) := by
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param i)) (TypedPure.op (.wk .top) .top (.wk (.wk .root)))
  exact S.sep _ h x

theorem Trim.unique {x y z : X} (S : Sets r) (a : Trim r i x y) (b : Trim r i x z) :
    y = z := S.ext _ _ fun w => (a w).trans (b w).symm

theorem Trim.read {x y : X} (a : Trim r i x y) :
    Reads r y k n ↔ r k i ∧ Reads r x k n := by
  constructor
  · rintro ⟨z,m,o⟩
    obtain ⟨b,u,v,h,q⟩ := (a z).mp m
    exact ⟨by rwa [(op_unique o q).1],z,b,o⟩
  rintro ⟨h,z,m,o⟩
  exact ⟨z,(a z).mpr ⟨m,k,n,h,o⟩,o⟩

theorem Trim.comp {x y z : X} (a : Trim r i x y) (b : Trim r k y z)
    (l : ∀ u, r u k → r u i) : Trim r k x z := by
  intro p
  apply (b p).trans
  constructor
  · exact fun h => ⟨((a p).mp h.1).1,h.2⟩
  rintro ⟨h,u,n,m,o⟩
  exact ⟨(a p).mpr ⟨h,u,n,l u m,o⟩,u,n,m,o⟩

def Default (r : X → X → Prop) (e x i n : X) :=
  Reads r x i n ∨ (n = e ∧ ∀ m, ¬ Reads r x i m)

theorem defaultFormula (r : X → X → Prop) (e : X) : Formula₃ r (Default r e) := by
  intro Δ instScope x i n hx hi hn
  unfold Default
  apply TypedPure.either (TypedPure.reads hx hi hn)
  apply TypedPure.both (.eq hn (.param e))
  apply TypedPure.all
  exact .neg (TypedPure.reads (.wk hx) (.wk hi) .top)

theorem defaultExists (r : X → X → Prop) (e x i : X) : ∃ n, Default r e x i n := by
  by_cases h : ∃ n, Reads r x i n
  · obtain ⟨n,k⟩ := h
    exact ⟨n,.inl k⟩
  exact ⟨e,.inr ⟨rfl,fun m k => h ⟨m,k⟩⟩⟩

theorem Default.member {e x : X} {H : Q.Cond → Prop} (C : Q.Context H)
    (empty : ∀ z, ¬ r z e) (one : ∀ a b, Reads r x i a → Reads r x i b → a = b)
    (a : Default r e x i n) (z : C.Universe) :
    C.mem z (C.eval n) ↔ ∃ m, Reads r x i m ∧ C.mem z (C.eval m) := by
  rcases a with h|⟨rfl,h⟩
  · refine ⟨fun b => ⟨n,h,b⟩,?_⟩
    rintro ⟨m,k,b⟩
    rwa [one n m h k]
  constructor
  · intro m
    obtain ⟨_,_,_,⟨p,k,_⟩,_⟩ := (C.entries _ _).mp m
    exact (empty p k).elim
  rintro ⟨m,b,_⟩
  exact (h m b).elim

end Stock
#print axioms Stock.Default.member
end LTF.CHOICE.Lift
