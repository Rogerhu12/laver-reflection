import LTF.CHOICE.CodeJump

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {i j k l m : Nat} {R T : Predicate}

def Safe (T : Predicate) (r : X → X → Prop) (b g d x δ : X) :=
  RankRegular r δ ∧
    (∃ V, RankStage r δ V ∧ r b V ∧ r g V ∧ r d V ∧ r x V) ∧
    ∃ n, Check r b δ n ∧ T r (four b g d n)

theorem Coded.safe (h : Coded T) :
    Coded (fun r a => Safe T r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Safe
  apply Coded.both Coded.rankRegular
  apply Coded.both
  · apply Coded.ex
    apply Coded.both Coded.rankStage
    code_logic
  apply Coded.ex
  exact Coded.both Coded.check h.four

def Principle (R T : Predicate) (r : X → X → Prop) :=
  ∀ b g d x, Lift.Iteration.Ordered r b g → R r (three b g d) → ∃ δ, Safe T r b g d x δ

theorem Coded.principle (u : Coded R) (v : Coded T) :
    Coded (fun r _ => Principle R T r) := by
  unfold Principle
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.ordered
  apply Coded.imp u.three
  apply Coded.ex
  exact v.safe

variable {b g d x δ : X} {P : Poset r}

theorem Safe.lower (B : Base r) (h : Safe T r b g d x δ) :
    r b (B.stage δ) ∧ r g (B.stage δ) ∧ r d (B.stage δ) ∧ r x (B.stage δ) := by
  obtain ⟨V,s,t⟩ := h.2.1
  rwa [B.stageEq h.1.1.1 s] at t

theorem Safe.jump (B : Base r) (h : Safe T r P.base P.graph d x δ)
    (u : Universal (jumpCode R) T) {H : P.Cond → Prop} (C : P.Context H) :
    Jump R C.mem (C.eval d) (C.check B δ) := by
  obtain ⟨n,h,t⟩ := h.2.2
  have e := (checkIff P B δ n).mp h
  subst n
  exact u.sound (P := P) (a := two d (P.checkName B δ)) t C

theorem safeOfDense (B : Base r) (reg : RankRegular r δ)
    (low : r P.base (B.stage δ) ∧ r P.graph (B.stage δ) ∧ r d (B.stage δ) ∧ r x (B.stage δ))
    (u : Universal (jumpCode R) T)
    (dense : ∀ p : P.Cond, ∃ (H : P.Cond → Prop) (C : P.Context H),
      H p ∧ Jump R C.mem (C.eval d) (C.check B δ)) :
    Safe T r P.base P.graph d x δ :=
  ⟨reg,⟨_,B.stageAt reg.1.1,low⟩,_,(checkIff P B δ _).mpr rfl,
    u.dense (P := P) (a := two d (P.checkName B δ)) dense⟩

def Chosen (T : Predicate) (r : X → X → Prop) (b g d x δ : X) :=
  Safe T r b g d x δ ∧ ∀ a, r a δ → ¬ Safe T r b g d x a

theorem Coded.chosen (h : Coded T) :
    Coded (fun r a => Chosen T r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Chosen
  apply Coded.both h.safe
  apply Coded.all
  exact Coded.imp Coded.mem (Coded.neg h.safe)

theorem Chosen.unique (B : Base r) {ν : X}
    (h : Chosen T r b g d x δ) (t : Chosen T r b g d x ν) : δ = ν := by
  rcases B.compareOrd h.1.1.1.1 t.1.1.1.1 with e|m|m
  · exact e
  · exact (t.2 _ m h.1).elim
  exact (h.2 _ m t.1).elim

#print axioms safeOfDense
end LTF.CHOICE.Syntax
