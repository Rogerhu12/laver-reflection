import LTF.CHOICE.Scope
import LTF.CHOICE.Fields

/-! The ordinal coordinates of an iteration history. No uniqueness
assumption on the rows is necessary for the growth argument. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {S t μ i j γ ν γ' ν' : X}

def Coordinate (r : X → X → Prop) (S i γ ν : X) :=
  ∃ d k l pool b g, Fields r S i γ d ν k l pool b g

structure Growth (r : X → X → Prop) (S t : X) : Prop where
  total : ∀ i, r i t → ∃ γ ν, Coordinate r S i γ ν
  law : ∀ i γ ν, r i t → Coordinate r S i γ ν → r γ ν ∧ RankRegular r ν
  later : ∀ i j γ ν γ' ν', r i j → r j t → Coordinate r S i γ ν →
    Coordinate r S j γ' ν' → Sub r ν γ'

def Supremum (r : X → X → Prop) (S t μ : X) :=
  ∀ x, r x μ ↔ ∃ i γ ν, r i t ∧ Coordinate r S i γ ν ∧ r x ν

theorem Coded.coordinate {i j k l : Nat} :
    Coded (fun r x => Coordinate r (x i) (x j) (x k) (x l)) := by
  unfold Coordinate
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.fields

theorem Coded.supremum {i j k : Nat} : Coded (fun r x => Supremum r (x i) (x j) (x k)) := by
  unfold Supremum
  apply Coded.all
  apply Coded.iff' Coded.mem
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.mem (Coded.both Coded.coordinate Coded.mem)

theorem coordinatePure {Γ : Type} [Scope X Γ] {u v w : Γ → X} (S : X)
    (hu : SlotVar id u) (hv : SlotVar id v) (hw : SlotVar id w) :
    TypedPure r id (fun z => Coordinate r S (u z) (v z) (w z)) := by
  apply (Coded.coordinate (i := 0) (j := 1) (k := 2) (l := 3)).pure
    (fun z => four S (u z) (v z) (w z))
  intro n
  match n with
  | 0 => exact .param S
  | 1 => exact hu
  | 2 => exact hv
  | _+3 => exact hw

theorem Supremum.unique (h : Supremum r S t μ) (B : Base r)
    {v : X} (k : Supremum r S t v) : μ = v :=
  B.ext _ _ fun x => (h x).trans (k x).symm

#print axioms Coded.coordinate
#print axioms Coded.supremum
end LTF.CHOICE.Syntax
