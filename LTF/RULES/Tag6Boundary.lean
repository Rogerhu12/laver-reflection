import LTF.H6.PieceLogic
import LTF.RULES.EqualityCompletion
import LTF.RULES.SubstFailure

/-! The exact tag-6 lane of the original checker. Equality completion
excludes an original negative sign; it does not produce the original
positive sign, which the checked regression already refutes. -/
namespace LTF.RULES.Tag6Boundary
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.LA2.Checker (WF Safe Subst)
open LTF.H6.Diagonal (atom)
open Tower (names selector)
open Choice (chart)
variable {M : Type} [Ops M] [IsPA M]

theorem nonnegative {h x y a d e : M}
    (formed : WF a) (safe : Safe x y a) (run : Subst x y a d) :
    ¬ Free.Negative (names h) (chart selector) (Norm.substitution x y a d) e := by
  intro negative
  obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp negative
  obtain ⟨table,compatible,law⟩ :=
    EqualityCompletion.table live (S (Norm.substitution x y a d)) e
  exact (forced table compatible).mp
    (law x y a d (lt_succ_self _) formed safe run)

private theorem different {k : Nat} {xs : List M} {b : M}
    (ne : k ≠ 6) (eq : H.pack k xs = pair (num 6) b) : False :=
  ne (num_inj.mp (pair_inj eq).1)

theorem raw {o c b : M} (checked : LA2.Checker.Cases o c)
    (tag : o = pair (num 6) b) :
    ∃ x y a d, WF a ∧ Safe x y a ∧ Subst x y a d ∧
      c = Norm.substitution x y a d := by
  cases checked with
  | k _ _ _ _ => exact (different (by decide) tag).elim
  | s _ _ _ _ _ _ => exact (different (by decide) tag).elim
  | contra _ _ _ _ => exact (different (by decide) tag).elim
  | inst _ _ _ _ _ _ _ => exact (different (by decide) tag).elim
  | dist _ _ _ _ _ _ => exact (different (by decide) tag).elim
  | refl _ => exact (different (by decide) tag).elim
  | repl x y a d formed safe run => exact ⟨x,y,a,d,formed,safe,run,rfl⟩

theorem noCompiled {o c b : M} (checked : LA2.Catalogue.Built o c)
    (tag : o = pair (num 6) b) : False := by
  cases checked with
  | k _ _ => exact different (by decide) tag
  | s _ _ _ => exact different (by decide) tag
  | contra _ _ => exact different (by decide) tag
  | selfInst _ _ => exact different (by decide) tag
  | dist _ _ _ _ _ => exact different (by decide) tag

/-- The unchanged checker, not a replacement-only checker. -/
theorem checked {ρ : Fin 8 → M} {out tail args : M}
    (shape : ρ 1 = row out (one 0 (pair (num 6) args)) tail)
    (proof : sat ρ (B.prfAt (.var 1) (.var 0))) :
    ρ 0 = out ∧ ∃ x y a d, WF a ∧ Safe x y a ∧ Subst x y a d ∧
      ρ 0 = Norm.substitution x y a d := by
  obtain ⟨output,source⟩ := LA2.Catalogue.source ρ proof out tail (num 6) args
    (small (by decide : 6 < 7)) shape
  refine ⟨output,?_⟩
  rcases source with rawSource | compiledSource
  · exact raw (LA2.Checker.splitLogical rawSource) rfl
  · exact (noCompiled compiledSource rfl).elim

theorem checkedNonnegative {ρ : Fin 8 → M} {out tail args h e : M}
    (shape : ρ 1 = row out (one 0 (pair (num 6) args)) tail)
    (proof : sat ρ (B.prfAt (.var 1) (.var 0))) :
    ¬ Free.Negative (names h) (chart selector) (ρ 0) e := by
  obtain ⟨_,x,y,a,d,formed,safe,run,output⟩ := checked shape proof
  rw [output]
  exact nonnegative formed safe run

#print axioms nonnegative
#print axioms checked
end LTF.RULES.Tag6Boundary
