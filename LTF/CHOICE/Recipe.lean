import LTF.CHOICE.Quota
import LTF.CHOICE.LiftRiseNames
import LTF.CHOICE.LiftOrderLocal
import LTF.CHOICE.JumpPrinciple

/-! Fix the compilers once. None of the parameters of a particular
forcing, model, or critical orbit is built into the resulting rule. -/
namespace LTF.CHOICE.Syntax
open G

structure Recipe where
  R : Predicate
  T : Predicate
  ready : Universal regularCode R
  jump : Universal (jumpCode R) T
  order : OrderCode
  rise : RiseCode

theorem recipe : Nonempty Recipe := by
  obtain ⟨R,T,u,v⟩ := jumpUniversal
  obtain ⟨o⟩ := orderCode
  obtain ⟨z⟩ := riseCode
  exact ⟨⟨R,T,u,v,o,z⟩⟩

namespace Recipe
variable (A : Recipe) {X : Type} {r : X → X → Prop}
  {i j k l m n p q u v : Nat}

def Line (r : X → X → Prop) (S t γ d ν K L U b g : X) :=
  Height r S t γ ∧ Ordinal r γ ∧
  A.order.Test r S t b g ∧ Lift.Iteration.Ordered r b g ∧
  Quota r t γ b g d ∧ Chosen A.T r b g d γ ν ∧
  A.rise.Names r b g d ν K L U

def Write (r : X → X → Prop) (t S z : X) :=
  ∃ γ d ν K L U b g, Entry r z γ d ν K L U b g ∧ A.Line r S t γ d ν K L U b g

theorem lineCode :
    Coded (fun r a => A.Line r (a i) (a j) (a k) (a l) (a m) (a n) (a p) (a q) (a u) (a v)) := by
  unfold Line
  apply Coded.both Coded.height
  apply Coded.both Coded.ordinal
  apply Coded.both A.order.coded
  apply Coded.both Coded.ordered
  apply Coded.both Coded.quota
  exact Coded.both A.jump.code.chosen A.rise.coded

theorem writeCode : Coded (fun r a => A.Write r (a i) (a j) (a k)) := by
  unfold Write
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.entry A.lineCode

theorem rule : Recursion.PartialRule r (A.Write r) where
  pure := by
    intro Γ instScope t S z ht hS hz
    apply (A.writeCode (i := 0) (j := 1) (k := 2)).pure (fun x => three (t x) (S x) (z x))
    intro n
    match n with
    | 0 => exact ht
    | 1 => exact hS
    | _+2 => exact hz
  localEq := by
    rintro t S T z e ⟨γ,d,ν,K,L,U,b,g,v,h,o,w,l,q⟩
    exact ⟨γ,d,ν,K,L,U,b,g,v,h.localEq e,o,A.order.localEq w e,l,q⟩

def Defined (r : X → X → Prop) (t z : X) :=
  Recursion.Computes r (Recursion.Complete (A.Write r)) t z

theorem definedCode : Coded (fun r a => A.Defined r (a i) (a j)) := by
  unfold Defined Recursion.Computes Recursion.History Recursion.Complete Recursion.Exact
  apply Coded.ex
  apply Coded.both _ Coded.reads
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.reads
  apply Coded.both
  · unfold Recursion.TotalAt
    code_logic
  apply Coded.either
  · apply Coded.both A.writeCode
    apply Coded.all
    exact Coded.imp A.writeCode Coded.eq
  apply Coded.both _ Coded.eq
  apply Coded.neg
  apply Coded.ex
  apply Coded.both A.writeCode
  apply Coded.all
  exact Coded.imp A.writeCode Coded.eq

#print axioms definedCode
end Recipe
end LTF.CHOICE.Syntax
