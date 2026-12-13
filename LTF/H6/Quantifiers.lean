import LTF.H6.Elimination
import LTF.H6.Readback

/-! Local quantified equations on arbitrary internal formula codes.
The positive universal can be read using *any* coding of an update.
An existential supplies a selected label and a single least update
that works at every challenge. -/
namespace LTF.H6.Quantifiers
open Laver.Arith
open LTF.A.Model
open Choice (chart atomT negativeT Positive negCode positiveF sat_positive
  sat_next sat_change sat_choose nextF changeF chooseF val_negative val_atom)
open Assignment (Change)
open Tower (names selector)
open Diagonal (atom)
open Names.Code (domF sat_dom)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

theorem universal (h i y e : M) :
    Positive (names h) (chart selector) (atom 4 i y) e ↔
      ∀ x, Names.domain x h → ∀ v, Change e i x v →
        Positive (names h) (chart selector) y v := by
  refine ⟨fun p _ d _ k => Copy.instantiate p d k,?_⟩
  intro a
  exact Tower.genAt i (fun x dx v u => a x dx v u.1)

theorem existential (h i y e : M) :
    Positive (names h) (chart selector) (negCode (atom 4 i (negCode y))) e ↔
      ∃ x, Names.domain x h ∧ chart selector i (negCode y) e x ∧
        ∃ v, Choice.Next e i x v ∧ Positive (names h) (chart selector) y v := by
  rw [Choice.negIff]
  constructor
  · intro no
    obtain ⟨x,d,t,v,n,f⟩ := Choice.selectorCounter no
    exact ⟨x,d,t,v,n,Readback.flip f⟩
  · rintro ⟨x,d,t,v,n,f⟩
    exact Choice.negativeAll (D := names h) (W := chart selector) d t n
      (Choice.negativeNeg f)

def allRule (h i y e : Term n) : Form n :=
  .all (.imp (domF (.var 0) h.lift)
    (.all (.imp (changeF e.lift.lift i.lift.lift (.var 1) (.var 0))
      (positiveF selector h.lift.lift y.lift.lift (.var 0)))))

def existsRule (h i y e : Term n) : Form n :=
  .ex (.and (domF (.var 0) h.lift)
    (.and (chooseF selector i.lift (negativeT y.lift) e.lift (.var 0))
      (.ex (.and (nextF e.lift.lift i.lift.lift (.var 1) (.var 0))
        (positiveF selector h.lift.lift y.lift.lift (.var 0))))))

theorem universalPA (h i y e : Term n) :
    Proof [] (.iff (positiveF selector h (atomT 4 i y) e) (allRule h i y e)) := by
  apply I.consequence
  intro A ops pa ρ _
  simp only [allRule,sat_iff,sat_positive,sat,sat_dom,sat_change,val_atom,val_lift]
  exact universal (val ρ h) (val ρ i) (val ρ y) (val ρ e)

theorem existentialPA (h i y e : Term n) :
    Proof [] (.iff (positiveF selector h (negativeT (atomT 4 i (negativeT y))) e)
      (existsRule h i y e)) := by
  apply I.consequence
  intro A ops pa ρ _
  simp only [existsRule,sat_iff,sat_positive,sat_ex,sat_and,sat_dom,sat_choose,
    sat_next,val_negative,val_atom,val_lift]
  exact existential (val ρ h) (val ρ i) (val ρ y) (val ρ e)

#print axioms universal
#print axioms existential
#print axioms universalPA
#print axioms existentialPA
end LTF.H6.Quantifiers