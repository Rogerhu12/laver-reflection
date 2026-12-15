import LTF.GROWTH.Small.Scene

/-! Read just the clauses of the original checker that are required
for the trial. In particular movement is by the same single row at
all the observed indices. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Laver.Arith (Term)
open LTF.D.Internal (hitF guardF witnessesF two)
open LTF.D.Internal.Supply (usable radix chain moved)
open LTF.D.Internal.Exact (guardTarget guardOutput rowsEq hasRowAt rowAt)
open LTF.TOP3.Command (satEdge edgeData)
variable {N : Nat}

def Hits (s c a x y i : M) :=
  ∃ u v, Digit s x i u ∧ Digit s y i v ∧ Act s c a u v

def Guarded (s c a y i : M) :=
  ∃ u v z, Digit s y i u ∧ Digit s y (S i) v ∧ Act s c a u z ∧ ¬ lt v z

def Free (s c a x : M) := ∀ i, lt i x → Act s c a i i

def Rows (H s c b x y : M) :=
  ∀ i, lt i H → ∃ a, (lt a (P s) ∧ Free s c a b) ∧
    (∀ j, lt j (S i) → Hits s c a x y j) ∧ Guarded s c a y i

omit [IsPA M] in
theorem satHit (ρ : Fin N → M) (b d p u v j : Term N) :
    sat ρ (hitF b d p u v j) ↔
    Hits (val ρ b) (val ρ d) (val ρ p) (val ρ u) (val ρ v) (val ρ j) := by
  simp only [Hits,hitF,sat_ex,sat_and,sat_read,sat_action,val_lift,val,ext_zero] <;> rfl

omit [IsPA M] in
theorem satGuard (ρ : Fin N → M) (b d p v j : Term N) :
    sat ρ (guardF b d p v j) ↔
    Guarded (val ρ b) (val ρ d) (val ρ p) (val ρ v) (val ρ j) := by
  change sat ρ (.ex (guardTarget b.lift d.lift p.lift v.lift j.lift (.var 0))) ↔ _
  simp only [Guarded,guardTarget,guardOutput,sat_ex,sat_and,sat_read,sat_action,
    Laver.Arith.next,val_lift,sat,val,ext_zero] <;> rfl

omit [IsPA M] in
theorem satRows (ρ : Fin N → M) (h b d p u v : Term N) :
    sat ρ (witnessesF h b d p u v) ↔
    Rows (val ρ h) (val ρ b) (val ρ d) (val ρ p) (val ρ u) (val ρ v) := by
  rw [rowsEq]
  simp only [Rows,Free,sat_below,hasRowAt,sat_ex,rowAt,sat_and,sat_fixes,
    LTF.D.Internal.Coordinates.transport,satHit,satGuard,Laver.Arith.next,
    two,val_lift,sat,val,ext_zero] <;> rfl

def Usable (l H s c B X : M) :=
  ∀ i, lt i (S l) → ∃ x, Digit (pow s (S H)) X i x ∧ ColumnM H s x ∧ edgeData H s c B x

def Chain (l H s c a X : M) :=
  ∀ i, lt i l → ∃ x y, Digit (pow s (S H)) X i x ∧ Digit (pow s (S H)) X (S i) y ∧
    edgeData H s c x y ∧ ∀ j, lt j (S H) → Hits s c a x y j

theorem satUsable (ρ : Fin N → M) (l h b d u v : Term N) :
    sat ρ (usable l h b d u v) ↔
    Usable (val ρ l) (val ρ h) (val ρ b) (val ρ d) (val ρ u) (val ρ v) := by
  simp only [Usable,usable,sat_below,sat_ex,sat_and,sat_read,sat_column,satEdge,
    radix,Laver.Arith.next,val_lift,val,ext_zero] <;> rfl

theorem satChain (ρ : Fin N → M) (l h b d p v : Term N) :
    sat ρ (chain l h b d p v) ↔
    Chain (val ρ l) (val ρ h) (val ρ b) (val ρ d) (val ρ p) (val ρ v) := by
  simp only [Chain,chain,sat_below,sat_adjacent,moved,sat_and,satEdge,satHit,
    radix,Laver.Arith.next,val_lift,val,ext_zero] <;> rfl

#print axioms satRows
#print axioms satChain
end LTF.GROWTH.Small
