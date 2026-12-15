import LTF.RULES.SelfLogic

/-! First-order arithmetic formulas for the persistent self-instantiation
reading. The signed witness records both finite supports and its cutoff.
These formulas do not change H6.r or the original Origin statements. -/
namespace LTF.RULES.SelfLogic
open Laver.Arith LTF.A.Model LTF.H6
open Choice (atomT val_atom assignedF sat_assigned)
open Names.Code (digit sat_digit)
open Tower (selector names)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

def lawF (cut t : Term n) : Form n :=
  .all (.all (.imp (.lt (atomT 4 (.var 1) (.var 0)) cut.lift.lift)
    (.imp (digit t.lift.lift (atomT 4 (.var 1) (.var 0)))
      (digit t.lift.lift (.var 0)))))

def compatibleF (p s cut e t : Term n) : Form n :=
  .and (Free.compatibleF p s cut e t) (lawF cut t)

def forcesF (p s cut c e : Term n) (yes : Bool) : Form n :=
  .and (.lt c cut) (.all (.imp
    (compatibleF p.lift s.lift cut.lift e.lift (.var 0))
    (if yes then digit (.var 0) c.lift else .neg (digit (.var 0) c.lift))))

def signedF (h c e : Term n) (yes : Bool) : Form n :=
  .ex (.ex (.ex (.and
    (Stable.liveF selector h.lift.lift.lift (.var 2) (.var 1))
    (forcesF (.var 2) (.var 1) (.var 0) c.lift.lift.lift e.lift.lift.lift yes))))

def positiveF (h c e : Term n) : Form n := signedF h c e true
def negF (h c e : Term n) : Form n := signedF h c e false

def validF (h c : Term n) : Form n :=
  .all (.imp (assignedF h.lift (.var 0)) (positiveF h.lift c.lift (.var 0)))

def holds (h c : LaverReflection.T) : LaverReflection.F :=
  fun n => validF (h n) (c n)

theorem sat_law (ρ : Fin n → M) (cut t : Term n) :
    sat ρ (lawF cut t) ↔ SelfExtension.Law (val ρ cut) (val ρ t) := by
  simp only [lawF,sat,sat_digit,val_atom,val_lift]
  <;> rfl

theorem sat_compatible (ρ : Fin n → M) (p s cut e t : Term n) :
    sat ρ (compatibleF p s cut e t) ↔
      Compatible (val ρ p) (val ρ s) (val ρ cut) (val ρ e) (val ρ t) := by
  simp only [compatibleF,sat_and,Free.sat_compatible,sat_law]
  <;> rfl

theorem sat_forcesTrue (ρ : Fin n → M) (p s cut c e : Term n) :
    sat ρ (forcesF p s cut c e true) ↔
      Forces (val ρ p) (val ρ s) (val ρ cut) (val ρ c) (val ρ e) True := by
  simp only [forcesF,↓reduceIte,sat_and,sat,sat_compatible,sat_digit,
    val_lift,Forces,iff_true]
  <;> rfl

theorem sat_forcesFalse (ρ : Fin n → M) (p s cut c e : Term n) :
    sat ρ (forcesF p s cut c e false) ↔
      Forces (val ρ p) (val ρ s) (val ρ cut) (val ρ c) (val ρ e) False := by
  simp only [forcesF,Bool.false_eq_true,↓reduceIte,sat_and,sat,sat_compatible,
    sat_digit,val_lift,Forces,iff_false]
  <;> rfl

theorem sat_forces (ρ : Fin n → M) (p s cut c e : Term n) (yes : Bool) :
    sat ρ (forcesF p s cut c e yes) ↔
      Forces (val ρ p) (val ρ s) (val ρ cut) (val ρ c) (val ρ e) (yes = true) := by
  cases yes
  · simp only [Bool.false_eq_true,sat_forcesFalse]
  · simp only [eq_self,sat_forcesTrue]

theorem sat_positive (ρ : Fin n → M) (h c e : Term n) :
    sat ρ (positiveF h c e) ↔ Positive (val ρ h) (val ρ c) (val ρ e) := by
  simp only [positiveF,signedF,sat_ex,sat_and,Stable.satLive,sat_forcesTrue,val_lift]
  <;> rfl

theorem sat_neg (ρ : Fin n → M) (h c e : Term n) :
    sat ρ (negF h c e) ↔ Negative (val ρ h) (val ρ c) (val ρ e) := by
  simp only [negF,signedF,sat_ex,sat_and,Stable.satLive,sat_forcesFalse,val_lift]
  <;> rfl

theorem sat_valid (ρ : Fin n → M) (h c : Term n) :
    sat ρ (validF h c) ↔ Valid (val ρ h) (val ρ c) := by
  simp only [validF,sat,sat_assigned,sat_positive,val_lift]
  <;> rfl

theorem holdsAt (ρ : Fin n → M) (h c : LaverReflection.T) :
    sat ρ (holds h c n) ↔ Valid (val ρ (h n)) (val ρ (c n)) :=
  sat_valid ρ _ _

theorem completionPA (h p s cut e : Term n) :
    Proof [] (.imp (Stable.liveF selector h p s)
      (.imp (assignedF h e)
        (.ex (compatibleF p.lift s.lift cut.lift e.lift (.var 0))))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,Stable.satLive,sat_assigned,sat_ex,sat_compatible,val_lift]
  exact fun live admitted => complete live admitted (val ρ cut)

theorem originalPA (h c e : Term n) :
    Proof [] (.imp (Free.positiveF selector h c e) (positiveF h c e)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Free.sat_positive,sat_positive]
  exact ofOriginal

theorem originalNegativePA (h c e : Term n) :
    Proof [] (.imp (Free.negF selector h c e) (negF h c e)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Free.sat_neg,sat_neg]
  exact ofOriginalNegative

theorem originalValidPA (h c : Term n) :
    Proof [] (.imp (Free.validF selector h c) (validF h c)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat,Free.sat_valid,sat_valid]
  exact ofOriginalValid

theorem mpPA (h a c e : Term n) :
    Proof [] (.imp (positiveF h a e)
      (.imp (positiveF h (atomT 3 a c) e) (positiveF h c e))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_positive,val_atom]
  exact fun minor major => mpAt minor major

theorem validMPPA (h a c : Term n) :
    Proof [] (.imp (validF h a) (.imp (validF h (atomT 3 a c)) (validF h c))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_valid,val_atom]
  exact fun minor major => mp minor major

theorem consistentPA (h c e : Term n) :
    Proof [] (.imp (assignedF h e) (.imp (positiveF h c e) (.neg (negF h c e)))) := by
  apply I.consequence
  intro N _ _ ρ _
  simp only [sat,sat_assigned,sat_positive,sat_neg]
  exact fun admitted yes no => exclude admitted yes no

theorem selfInstPA (h i a : Term n) :
    Proof [] (validF h (atomT 3 (atomT 4 i a) a)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [sat_valid,val_atom,val_atom]
  exact selfInstValid (val ρ h) (val ρ i) (val ρ a)

#print axioms completionPA
#print axioms originalPA
#print axioms originalNegativePA
#print axioms originalValidPA
#print axioms mpPA
#print axioms validMPPA
#print axioms consistentPA
#print axioms selfInstPA
end LTF.RULES.SelfLogic
