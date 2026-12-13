import LTF.A.Henkin
import LTF.F.Internal

/-! Finite open sequents by the shared completeness theorem. -/
namespace LTF.I
open Laver.Arith (Term Form Proof Context)
open A.Model
variable {n : Nat}

private theorem general {p : Form n}
    (h : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin n → M), sat ρ p) :
    Proof [] p := by
  induction n with
  | zero => exact completeness fun M _ _ => h M _
  | succ n ih => exact (ih (p := .all p) fun M _ _ ρ x => h M (ext x ρ)).fresh

theorem consequence {Γ : Context n} {p : Form n}
    (h : ∀ (M : Type) [Ops M] [IsPA M] (ρ : Fin n → M), SatCtx ρ Γ → sat ρ p) :
    Proof Γ p := by
  induction Γ generalizing p with
  | nil => exact general fun M _ _ ρ => h M ρ (by simp [SatCtx])
  | cons q Γ ih =>
    have imp : Proof Γ (.imp q p) :=
      ih (p := .imp q p) fun M _ _ ρ ctx hq => h M ρ (ctx.cons hq)
    exact (imp.more _).mp (.here _ _)

theorem sat_skip {M : Type} [Ops M] (ρ : Fin n → M) (x y : M) (p : Form (n+1)) :
    sat (ext y (ext x ρ)) (F.Internal.skip p) ↔ sat (ext y ρ) p := by
  rw [F.Internal.skip, sat_sub]
  have f : (fun i => val (ext y (ext x ρ)) ((Laver.Arith.Sub.shift n).up i)) = ext y ρ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [f]

end LTF.I
