import LTF.H6.Boolean

/-! Internal Boolean syntax, with equality and membership on arbitrary
variable names. A formation certificate need only contain subformulas of
the supplied code. No evaluation or decision is stored in this certificate. -/
namespace LTF.H6.BoolSigns
open Laver.Arith
open LTF.A.Model
open Names.Code (alt digit sat_alt sat_digit)
open Choice (atomT negativeT positiveF validF negCode chart)
open Diagonal (atom)
variable {M : Type} [Ops M] {n : Nat}

def Step (t z : M) :=
  ∃ i j, z = atom 0 i j ∨ z = atom 1 i j ∨
    (z = negCode i ∧ bit t i) ∨ (z = atom 3 i j ∧ bit t i ∧ bit t j)

def Boolean (c : M) := ∃ t, bit t c ∧ ∀ z, bit t z → Step t z

def stepF (t z : Term n) : Form n :=
  .ex (.ex (alt (.eq z.lift.lift (atomT 0 (.var 1) (.var 0)))
    (alt (.eq z.lift.lift (atomT 1 (.var 1) (.var 0)))
    (alt (.and (.eq z.lift.lift (negativeT (.var 1))) (digit t.lift.lift (.var 1)))
    (.and (.eq z.lift.lift (atomT 3 (.var 1) (.var 0)))
      (.and (digit t.lift.lift (.var 1)) (digit t.lift.lift (.var 0))))))))

def booleanF (c : Term n) : Form n :=
  .ex (.and (digit (.var 0) c.lift)
    (.all (.imp (digit (.var 1) (.var 0)) (stepF (.var 1) (.var 0)))))

theorem sat_step (ρ : Fin n → M) (t z : Term n) :
    sat ρ (stepF t z) ↔ Step (val ρ t) (val ρ z) := by
  simp only [stepF,sat_ex,sat_alt,sat_and,sat,sat_digit,Choice.val_atom,
    Choice.val_negative,val_lift]
  <;> rfl

theorem sat_boolean (ρ : Fin n → M) (c : Term n) :
    sat ρ (booleanF c) ↔ Boolean (val ρ c) := by
  simp only [booleanF,sat_ex,sat_and,sat,sat_step,sat_digit,val_lift]
  <;> rfl

variable [IsPA M]

theorem decisionDef (w : Form 4) (h e : M) :
    Definable (Decided (Tower.names h) (chart w) e) := by
  let p : Form 3 := alt (positiveF w (.var 2) (.var 0) (.var 1))
    (positiveF w (.var 2) (negativeT (.var 0)) (.var 1))
  let σ := ext e (ext h Fin.elim0)
  have hp (c : M) : sat (ext c σ) p ↔ Decided (Tower.names h) (chart w) e c := by
    unfold p
    rw [sat_alt,Choice.sat_positive,Choice.sat_positive,Choice.val_negative,Choice.negIff]
    rfl
  have eq : Decided (Tower.names h) (chart w) e = (fun c => sat (ext c σ) p) :=
    funext (fun c => propext (hp c).symm)
  rw [eq]
  apply Cutoff.dp_sat (n := 1) p (fun r => ext (r 0) σ)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact dt_var 0
  · exact dt_const (σ k)

/-- The induction formula is itself definable over the arbitrary PA
model. In particular a nonstandard code does not require an external tree. -/
theorem decideBoolean (w : Form 4) (h e c : M) (f : Boolean c) :
    Decided (Tower.names h) (chart w) e c := by
  obtain ⟨t,seen,closure⟩ := f
  let R := Decided (Tower.names h) (chart w) e
  have dp : Definable (fun z => bit t z → R z) := by
    unfold Definable
    apply dp_imp
    · apply dp_bit <;> definable
    · exact decisionDef w h e
  suffices bit t c → R c from this seen
  apply strong_induction_on c dp
  intro z ih hz
  obtain ⟨i,j,k|k|⟨k,u⟩|⟨k,u,v⟩⟩ := closure z hz
  · rw [k]
    exact equality i j
  · rw [k]
    exact member i j
  · subst z
    exact Decided.neg (ih i (Choice.negSmall i) u)
  · subst z
    exact Decided.imp (ih i (Choice.leftSmall 3 i j) u)
      (ih j (Choice.rightSmall 3 i j) v)

def kTerm (a b : Term n) := atomT 3 a (atomT 3 b a)
def sTerm (a b c : Term n) :=
  atomT 3 (atomT 3 a (atomT 3 b c)) (atomT 3 (atomT 3 a b) (atomT 3 a c))
def contraTerm (a b : Term n) :=
  atomT 3 (atomT 3 (negativeT b) (negativeT a)) (atomT 3 a b)

theorem kPA (w : Form 4) (h a b : Term n) :
    Proof [] (.imp (booleanF a) (.imp (booleanF b) (validF w h (kTerm a b)))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [sat,sat_boolean,sat,sat_boolean,Choice.sat_valid]
  intro f g e _
  exact K (decideBoolean w (val ρ h) e _ f) (decideBoolean w (val ρ h) e _ g)

theorem sPA (w : Form 4) (h a b c : Term n) :
    Proof [] (.imp (booleanF a) (.imp (booleanF b)
      (.imp (booleanF c) (validF w h (sTerm a b c))))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [sat,sat_boolean,sat,sat_boolean,sat,sat_boolean,Choice.sat_valid]
  intro f g k e _
  exact Srule (decideBoolean w (val ρ h) e _ f) (decideBoolean w (val ρ h) e _ g)
    (decideBoolean w (val ρ h) e _ k)

theorem contraPA (w : Form 4) (h a b : Term n) :
    Proof [] (.imp (booleanF a) (.imp (booleanF b) (validF w h (contraTerm a b)))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [sat,sat_boolean,sat,sat_boolean,Choice.sat_valid]
  intro f g e _
  exact contra (decideBoolean w (val ρ h) e _ f) (decideBoolean w (val ρ h) e _ g)

/-- An actual K instance containing both kinds of atom, with no
formation assumption or numeral bound on any of the four indices. -/
theorem mixedK (w : Form 4) (h i j k l : Term n) :
    Proof [] (validF w h (kTerm (atomT 1 i j) (atomT 0 k l))) := by
  apply I.consequence
  intro A o pa ρ _
  rw [Choice.sat_valid]
  intro e _
  exact K (member (val ρ i) (val ρ j)) (equality (val ρ k) (val ρ l))

#print axioms decideBoolean
#print axioms kPA
#print axioms sPA
#print axioms contraPA
#print axioms mixedK
end LTF.H6.BoolSigns
