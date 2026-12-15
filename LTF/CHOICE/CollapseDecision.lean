import LTF.CHOICE.CollapseSuccessorCode
import LTF.CHOICE.LiftForce

/-! A decision is forced by a single condition. Richness is used
only to compare two decisions at that same condition. -/
namespace LTF.CHOICE.Syntax
open LTF.G
variable {X : Type} {r : X → X → Prop} {P : Poset r} {H : P.Cond → Prop}
  {b g γ n m p d x z : X} {i j k l u : Nat}

theorem decisionIff (P : Poset r) (B : Base r) (γ p d : X) :
    DecidesSuccessor r P.base P.graph γ p d ↔ Ordinal r d ∧
      atName successorTest P (two (P.checkName B γ) (P.checkName B d)) p := by
  constructor
  · rintro ⟨o,x,y,t,v,q⟩
    rw [← (checkIff P B γ x).mp t,← (checkIff P B d y).mp v] at q
    exact ⟨o,q⟩
  exact fun h => ⟨h.1,_,_,(checkIff P B _ _).mpr rfl,(checkIff P B _ _).mpr rfl,h.2⟩

theorem DecidesSuccessor.sound (B : Base r) (C : P.Context H) {q : P.Cond} (m : H q)
    (e : DecidesSuccessor r P.base P.graph γ q.val d) :
    Collapse.Successor C.mem (C.check B γ) (C.check B d) :=
  (successorTestSpec.truth C (two (P.checkName B γ) (P.checkName B d))).mpr
    ⟨q,m,((decisionIff P B _ _ _).mp e).2⟩

theorem decides (B : Base r) (C : P.Context H) (o : Ordinal r d)
    (u : Collapse.Successor C.mem (C.check B γ) (C.check B d)) :
    ∃ q : P.Cond, H q ∧ DecidesSuccessor r P.base P.graph γ q.val d := by
  obtain ⟨q,m,l⟩ := (successorTestSpec.truth C
    (two (P.checkName B γ) (P.checkName B d))).mp u
  exact ⟨q,m,(decisionIff P B _ _ _).mpr ⟨o,l⟩⟩

theorem singleDecision (P : Poset r) (B : Base r) (rich : Lift.Rich r)
    (m : r p P.base) (a : DecidesSuccessor r P.base P.graph γ p d)
    (e : DecidesSuccessor r P.base P.graph γ p x) : d = x := by
  let q : P.Cond := ⟨p,m⟩
  obtain ⟨K,u,k⟩ := rich P q
  let C : P.Context K := ⟨B.rows,B.sep,u⟩
  exact C.checkInject B d x ((DecidesSuccessor.sound B C k a).unique
    (C.base B) (DecidesSuccessor.sound B C k e))

theorem decisionFormula (r : X → X → Prop) (b g γ : X) :
    Collapse.Formula r (DecidesSuccessor r b g γ) := by
  intro Γ instScope p d hp hd
  apply (Coded.decidesSuccessor (i := 0) (j := 1) (k := 2) (l := 3) (u := 4)).pure
    (fun z => five b g γ (p z) (d z))
  intro n
  match n with
  | 0 => exact .param b
  | 1 => exact .param g
  | 2 => exact .param γ
  | 3 => exact hp
  | _+4 => exact hd

#print axioms singleDecision
end LTF.CHOICE.Syntax
