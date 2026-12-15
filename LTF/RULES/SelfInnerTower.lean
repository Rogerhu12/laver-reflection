import LTF.RULES.SelfInnerRestrict
import LTF.RULES.SelfInnerCode

namespace LTF.RULES.SelfInner
open Laver.Arith
open LTF.A.Model hiding slot
open LTF.H6
open LaverReflection (slot N)
open Tower (names selector budget kept)

def level (w : Form 4) : Form 9 :=
  Descent.atSuffix (SelfInner.holds (slot 8) w (slot 9) 10)

def bottom (w : Form 4) : Form 7 :=
  SelfInner.holds (N 0) w (slot 6) 7

variable {M : Type} [Ops M] [IsPA M]

theorem back {Γ : Context 8} (w : Form 4) :
    Proof Γ (G.Derivation.backward (level (kept w))) := by
  apply I.consequence
  intro A ops pa ρ _
  apply (Descent.backwardAt _ ρ).mpr
  intro h high
  apply (Descent.atSuffixAt _ ρ h).mpr
  intro suffix c checked
  have yes := (Descent.atSuffixAt _ ρ (S h)).mp high suffix c checked
  apply (SelfInner.holdsAt _ (slot 8) (kept w) (slot 9)).mpr
  apply lower (h := h) (q := c) (w := w)
  exact (SelfInner.holdsAt (ext c (ext (S h) ρ)) (slot 8) (kept w) (slot 9)).mp yes

theorem zero {Γ : Context 8} (w : Form 4) :
    Proof Γ (.imp ((level w).inst (.num 0)) (I.Lines.valid (bottom w)).lift) := by
  apply I.consequence
  intro A ops pa ρ _ high
  let σ : Fin 6 → A := fun i => ρ i.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) σ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split,sat_inst,level,Descent.atSuffixAt,sat_lift] at high
  rw [split,sat_lift,I.Lines.valid,sat,sat]
  intro suf q
  rw [sat,I.Lines.prf,I.sat_skip]
  intro checked
  have y := high suf q checked
  rw [bottom,SelfInner.holdsAt]
  rw [SelfInner.holdsAt] at y
  exact y

theorem descend {Γ : Context 8} (w : Form 4) (t : Term 8)
    (top : Proof Γ ((level (kept w)).inst t)) :
    Proof Γ (I.Lines.valid (bottom (kept w))).lift :=
  (zero _).mp (G.Derivation.descend _ t (back w) top)

theorem allLevels : Proof [] (G.Derivation.backward (level selector)) := back budget


#print axioms lower
#print axioms zero
#print axioms allLevels
#print axioms descend
end LTF.RULES.SelfInner
