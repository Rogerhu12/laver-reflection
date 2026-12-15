import LTF.CHOICE.Scope
import LTF.CHOICE.GroundJump
import LTF.CHOICE.TapeOrbitStep
import LTF.CHOICE.TapeBaseSegment

namespace LTF.CHOICE
open G A.Model DESCENT

namespace Syntax
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {j : X → Y} {R T : Predicate} {M : Type} [Ops M] [IsPA M]

theorem reflectJump (w : World M Z) {B : Base s} {F : Base w.mem}
    {δ : Y} {k m : Y → Z}
    (S : Collapse.Step B F δ k m)
    (E : Collapse.TVMap r s j) (low : ∀ x, s (j x) (B.stage δ))
    (u : Universal regularCode R) (v : Universal (jumpCode R) T) :
    Principle R T r := by
  intro b g d x ob ok
  have ord : Lift.Iteration.Ordered s (j b) (j g) :=
    ((Coded.ordered (i := 0) (j := 1)).move E (two b g)).mp ob
  have ready : R s (three (j b) (j g) (j d)) :=
    ((u.code.three (i := 0) (j := 1) (k := 2)).move E (three b g d)).mp ok
  have p : Coded (fun r a => ∃ ν, Safe T r (a 0) (a 1) (a 2) (a 3) ν) := by
    apply Coded.ex
    exact v.code.safe
  apply (p.move E (four b g d x)).mpr
  exact ⟨δ,forceJump w S u v ord.poset ⟨low b,low g,low d,low x⟩ ready⟩

theorem Principle.choose {b g d x : X} (h : Principle R T r) (B : Base r) (t : Coded T)
    (o : Lift.Iteration.Ordered r b g) (m : R r (three b g d)) :
    ∃ δ, Chosen T r b g d x δ := by
  obtain ⟨δ,a⟩ := h b g d x o m
  have c := t.safe (i := 1) (j := 2) (k := 3) (l := 4) (m := 0)
  have p : TypedPure r id (Safe T r b g d x) := by
    apply c.pure (fun z => push (four b g d x) z)
    rintro (_|n)
    · exact .root
    exact .param (four b g d x n)
  obtain ⟨ν,_,good,first⟩ := B.toSets.least p (B.succOrd a.1.1.1).1 ⟨_,B.step δ,a⟩
  exact ⟨ν,good,first⟩
end Syntax

namespace Orbit
open Syntax
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i : M} (O : Orbit w k d) {R T : Syntax.Predicate}

noncomputable def model (h : le i d) : World M (O.Layer i) :=
  O.D.world (O.stage i) (O.omega h)

theorem layerBase (h : le i d) : Base (O.rel i) :=
  O.D.baseSegment _ (O.omega h) (O.limit h) (O.stageAt h) (O.bounds h) (O.large h)

theorem firstJump (h : lt (S (num 0)) d)
    (u : Universal regularCode R) (v : Universal (jumpCode R) T) :
    Principle R T (O.rel (num 0)) := by
  have a := lt_succ_self (num 0 : M)
  have b := le_of_lt h
  have c := succ_le_of_lt h
  obtain ⟨m,t⟩ := O.criticalStep h (O.layerBase b) (O.layerBase c)
  have low x := (O.layerRange a b (O.layerBase b) _).mpr ⟨x,rfl⟩
  exact reflectJump (O.model c) (F := O.layerBase c) t (O.inclusion (le_of_lt a) b) low u v

theorem principle (h : lt (S (num 0)) d) (l : le i d)
    (u : Universal regularCode R) (v : Universal (jumpCode R) T) :
    Principle R T (O.rel i) :=
  ((u.code.principle v.code).move (O.inclusion (zero_le i) l)
    (fun _ => O.omega (zero_le d))).mp (O.firstJump h u v)

#print axioms principle
end Orbit
end LTF.CHOICE
