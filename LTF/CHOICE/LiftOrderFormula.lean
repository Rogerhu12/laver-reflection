import LTF.CHOICE.LiftOrderTests

/-! A uniform formula for the order at an initial segment of a
history. No parameters other than the history and the cut are needed. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

namespace OrderCode
variable (A : OrderCode)

def Listed (r : X → X → Prop) (S i b g : X) :=
  ∃ γ d ν k l pool, Fields r S i γ d ν k l pool b g

def HasName (r : X → X → Prop) (S i n : X) :=
  ∃ γ d ν k l pool b g, Fields r S i γ d ν k l pool b g ∧
    Ladder.Level r pool b n ∧ A.Accept r b g d k l n

def AtEdge (r : X → X → Prop) (S i x y : X) :=
  ∃ b g p e m, Listed r S i b g ∧ Stock.Trim r i x p ∧
    (∀ z, ¬ r z e) ∧ Stock.Default r e x i m ∧
    ∀ n, Reads r y i n → A.CheckSub r b g p n m

def Support (r : X → X → Prop) (t x : X) :=
  (∀ z, r z x → ∃ i n, r i t ∧ OP r i n z) ∧
    ∀ i, r i t → ∀ n m, Reads r x i n → Reads r x i m → n = m

def Good (r : X → X → Prop) (S t x : X) :=
  Support r t x ∧
    (∀ i, r i t → ∀ n, Reads r x i n → A.HasName r S i n) ∧
    ∀ i, r i t ∨ i = t → Direct r S i → Ladder.Bounded r t x i

def Test (r : X → X → Prop) (S t b g : X) :=
  Closed r t ∧
  (∀ x, r x b ↔ A.Good r S t x) ∧
  (∀ z, r z g → ∃ x y, OP r x y z) ∧
  ∀ x y, Reads r g x y ↔ r x b ∧ r y b ∧ ∀ i, r i t → A.AtEdge r S i x y

variable {i j k l : Nat}

theorem listedCode : Coded (fun r a => Listed r (a i) (a j) (a k) (a l)) := by
  unfold Listed
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.fields

theorem levelCode : Coded (fun r a => Ladder.Level r (a i) (a j) (a k)) := by
  unfold Ladder.Level
  code_logic

theorem hasNameCode : Coded (fun r a => A.HasName r (a i) (a j) (a k)) := by
  unfold HasName
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.fields (Coded.both levelCode A.acceptCode)

theorem trimCode : Coded (fun r a => Stock.Trim r (a i) (a j) (a k)) := by
  unfold Stock.Trim
  code_logic

theorem defaultCode : Coded (fun r a => Stock.Default r (a i) (a j) (a k) (a l)) := by
  unfold Stock.Default
  code_logic

theorem edgeCode : Coded (fun r a => A.AtEdge r (a i) (a j) (a k) (a l)) := by
  unfold AtEdge
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.both listedCode
  apply Coded.both trimCode
  apply Coded.both
  · apply Coded.all
    exact Coded.neg Coded.mem
  apply Coded.both defaultCode
  apply Coded.all
  exact Coded.imp Coded.reads A.checkCode

theorem supportCode : Coded (fun r a => Support r (a i) (a j)) := by
  unfold Support
  code_logic

theorem boundCode : Coded (fun r a => Ladder.Bounded r (a i) (a j) (a k)) := by
  unfold Ladder.Bounded
  code_logic

theorem goodCode : Coded (fun r a => A.Good r (a i) (a j) (a k)) := by
  unfold Good
  apply Coded.both supportCode
  apply Coded.both
  · apply Coded.all
    apply Coded.imp Coded.mem
    apply Coded.all
    exact Coded.imp Coded.reads A.hasNameCode
  apply Coded.all
  exact Coded.imp (Coded.either Coded.mem Coded.eq) (Coded.imp Coded.direct boundCode)

theorem coded : Coded (fun r a => A.Test r (a i) (a j) (a k) (a l)) := by
  unfold Test
  apply Coded.both Coded.transitive
  apply Coded.both
  · apply Coded.all
    exact Coded.iff' Coded.mem A.goodCode
  apply Coded.both
  · code_logic
  apply Coded.all
  apply Coded.all
  apply Coded.iff' Coded.reads
  apply Coded.both Coded.mem
  apply Coded.both Coded.mem
  apply Coded.all
  exact Coded.imp Coded.mem A.edgeCode

#print axioms coded
end OrderCode
end LTF.CHOICE.Syntax
