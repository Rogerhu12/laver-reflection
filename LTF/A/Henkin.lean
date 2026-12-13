import LTF.A.HenkinDomain

/-!
# Completeness for the shared first-order calculus

An unprovable sentence yields a chain starting with its negation. The truth
lemma identifies satisfaction in its quotient model with eventual derivability.
All Peano axioms, including every instance of induction with parameters, hold
there by substitution admissibility. This construction is entirely external.
-/

namespace LTF.A.Model
open Laver.Arith (Term Form Proof PA)
namespace Henkin

variable {n : Nat} {p : Form 0}

theorem truth (hp : ¬ PA p) (ρ : Family n) (q : Form n) :
    sat (assign p ρ) q ↔ EventuallyProved p ρ q := by
  induction q with
  | eq t u =>
    simp only [sat,val_assign,cls_eq,Eqv,at_stage,EventuallyProved,Form.sub]
  | lt t u =>
    simp only [sat,val_assign,cls_lt,Less,at_stage,EventuallyProved,Form.sub]
  | neg q ih =>
    rw [sat,ih,neg_iff hp]
  | imp q r ih jh =>
    rw [sat,ih,jh,imp_iff]
  | all q ih =>
    rw [sat,all_iff hp]
    constructor
    · intro h x
      apply (ih (put x ρ)).mp
      rw [assign_put]
      exact h _
    · intro h u
      have g := (ih (put (rep u) ρ)).mpr (h (rep u))
      rw [assign_put,cls_rep] at g
      exact g

theorem isPA (hp : ¬ PA p) : IsPA (Domain p) := by
  constructor
  intro n q h η
  rw [← assign_rep η, truth hp]
  exact base_held _ _ h

theorem falsifies (hp : ¬ PA p) : ¬sat (M := Domain p) Fin.elim0 p := by
  have e : assign p (n:=0) Fin.elim0 = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  have a := (truth hp Fin.elim0 p.neg).mpr (initial p)
  rw [e,sat] at a
  exact a

end Henkin

theorem completeness {p : Form 0} (h : Valid p) : PA p := by
  apply Classical.byContradiction
  intro hp
  letI : IsPA (Henkin.Domain p) := Henkin.isPA hp
  exact Henkin.falsifies hp (h (Henkin.Domain p))

end LTF.A.Model
