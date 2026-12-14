import LTF.H6.FreeInterpretation
import LTF.H6.KFailure

/-! The unrestricted propositional axiom schemes at every PA arity.
Every argument may itself be quantified. No formation certificate,
truth table for quantified formulas, or representation of the code as
a standard finite syntax tree is required. -/
namespace LTF.H6.Free
open Laver.Arith
open LTF.A.Model
open BoolSigns (kCode sCode contraCode kTerm sTerm contraTerm)
open Choice (Choices negCode leftSmall rightSmall)
open Diagonal (atom)
variable {M : Type} [Ops M] {n : Nat}

def Tautology (c : M) := ∀ t, Laws (S c) t → bit t c

variable [IsPA M] {D : M → Prop} {W : Choices M} {k t c : M}

theorem zeroMask (D : M → Prop) (W : Choices M) (b : M) :
    Mask D W b (num 0) (num 0) := by
  intro c e h
  exact (not_lt_zero _ (Names.bit_lt (h.elim id id))).elim

theorem Tautology.valid (h : Tautology c) : Valid D W c := by
  intro e _ b
  exact ⟨num 0,num 0,zeroMask D W b,fun u a => ⟨fun _ => trivial,fun _ => h u a.1⟩⟩

theorem Laws.imp {a d : M} (h : Laws (S (atom 3 a d)) t) :
    bit t (atom 3 a d) ↔ (bit t a → bit t d) :=
  (h _ (lt_succ_self _) a).2 d rfl

theorem Laws.left {a d : M} (h : Laws (S (atom 3 a d)) t) : Laws (S a) t :=
  fun _ b => h _ (lt_of_lt_of_le b
    (le_of_lt (succ_lt_succ (leftSmall 3 a d))))

theorem Laws.right {a d : M} (h : Laws (S (atom 3 a d)) t) : Laws (S d) t :=
  fun _ b => h _ (lt_of_lt_of_le b
    (le_of_lt (succ_lt_succ (rightSmall 3 a d))))

theorem Laws.neg {a : M} (h : Laws (S (negCode a)) t) :
    bit t (negCode a) ↔ ¬ bit t a :=
  (h _ (lt_succ_self _) a).1 rfl

theorem tautK (a b : M) : Tautology (kCode a b) := by
  intro t h
  unfold kCode at h ⊢
  exact h.imp.mpr (fun x => h.right.imp.mpr (fun _ => x))

theorem tautS (a b c : M) : Tautology (sCode a b c) := by
  intro t h
  unfold sCode at h ⊢
  refine h.imp.mpr (fun f => h.right.imp.mpr (fun g => h.right.right.imp.mpr (fun x => ?_)))
  have y := h.right.left.imp.mp g x
  exact h.left.right.imp.mp (h.left.imp.mp f x) y

theorem tautContra (a b : M) : Tautology (contraCode a b) := by
  intro t h
  unfold contraCode at h ⊢
  refine h.imp.mpr (fun f => h.right.imp.mpr (fun x => ?_))
  apply Classical.byContradiction
  intro no
  exact h.left.right.neg.mp (h.left.imp.mp f (h.left.left.neg.mpr no)) x

theorem K (a b : M) : Valid D W (kCode a b) := (tautK a b).valid

theorem Srule (a b c : M) : Valid D W (sCode a b c) := (tautS a b c).valid

theorem contra (a b : M) : Valid D W (contraCode a b) := (tautContra a b).valid

theorem kPA (w : Form 4) (h a b : Term n) :
    Proof [] (validF w h (kTerm a b)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_valid]
  exact K (val ρ a) (val ρ b)

theorem sPA (w : Form 4) (h a b c : Term n) :
    Proof [] (validF w h (sTerm a b c)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_valid]
  exact Srule (val ρ a) (val ρ b) (val ρ c)

theorem contraPA (w : Form 4) (h a b : Term n) :
    Proof [] (validF w h (contraTerm a b)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_valid]
  exact contra (val ρ a) (val ρ b)

/-- The same one-line tape and the same formula as in the previous
counterexample, with no increase in the selector budget. -/
theorem longPath (n : Nat) (w : Form 4) (h : Term 0) :
    PA (validF w h (.num (KFailure.axiomK n).code)) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_valid,val,KFailure.axiomCode]
  exact K _ _

theorem repaired : PA (.and
    (B.prfAt (.num (B.tapeCode (KFailure.tape 4))) (.num (KFailure.axiomK 4).code))
    (validF Tower.selector (.num 0) (.num (KFailure.axiomK 4).code))) :=
  .pair (KFailure.oneLine 4) (longPath 4 Tower.selector (.num 0))

#print axioms kPA
#print axioms sPA
#print axioms contraPA
#print axioms repaired
end LTF.H6.Free
