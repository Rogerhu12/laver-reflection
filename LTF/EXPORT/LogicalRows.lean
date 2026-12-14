import LTF.EXPORT.LogicalTickets

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
open LTF.B.Internal
variable {M : Type} [Ops M] [IsPA M]

theorem circuitNamed (ρ : Fin 9 → M)
    (h : sat ρ (B.Internal.Horn.prov numeralRules B.Internal.Replay.numbers)) :
    ∀ v : Nat, Named (num v) (val ρ (Circuit.num v)) := by
  obtain ⟨ha,hb⟩ := ticketNamed ρ (.var 0) (.var 1) (.var 2) h
  intro v
  have prev : Named (num (1-v)) (val ρ (Circuit.prev (1-v))) := by
    have casesPrev : 1-v = 0 ∨ 1-v = 1 := by omega
    rcases casesPrev with e | e
    · simpa only [e,Circuit.prev,if_pos rfl,val] using ha
    · simpa only [e,Circuit.prev,if_neg (by decide : ¬ (1 : Nat) = 0),val] using hb
  change Named (num v) (val ρ (B.Internal.packT (1-v)
    (Circuit.prev (1-v)) (.num (B.succAt (1-v) v).code)))
  rw [valPack]
  exact packNamed v (1-v) prev

theorem exprFacts (ρ : Fin 9 → M)
    (numbers : ∀ v : Nat, Named (num v) (val ρ (Circuit.num v))) (a : B.X) :
    Formed (val ρ (expr Circuit.regs a)) ∧
    Self (val ρ (expr Circuit.regs a)) ∧
    ∀ x : Nat, a.occurs x = false → Absent (val ρ (expr Circuit.regs a)) (num x) := by
  induction a with
  | lit a =>
    exact ⟨literalFormed a,literalSelf a,fun x h => literalAbsentAt a x h⟩
  | num v =>
    refine ⟨(numbers v).1,(numbers v).2.1,?_⟩
    intro x h
    have xv : x ≠ v := by simpa [B.X.occurs] using h
    exact (numbers v).2.2 (num x) (fun e => xv (num_inj.mp e))
  | neg a ih =>
    refine ⟨ih.1.not,ih.2.1.not,?_⟩
    intro x h
    exact (ih.2.2 x h).not
  | imp a b ih jh =>
    refine ⟨ih.1.arrow jh.1,ih.2.1.arrow jh.2.1,?_⟩
    intro x h
    rw [B.X.occurs,Bool.or_eq_false_iff] at h
    exact (ih.2.2 x h.1).arrow (jh.2.2 x h.2)
  | all v a ih =>
    refine ⟨Formed.all (num v) ih.1,Self.all (num v) ih.2.1,?_⟩
    intro x h
    by_cases e : x = v
    · subst x
      exact Absent.bound _ _
    · have h' : a.occurs x = false := by simpa [B.X.occurs,e] using h
      exact Absent.all (num v) (ih.2.2 x h')

/-- The five dynamic logical leaves of the fixed generator are produced
by the independent checker, including at nonstandard numeral indices. -/
theorem logicalRows : B.Recode.LogicalRows M := by
  intro p a typed logical ρ h
  have facts := exprFacts ρ (circuitNamed ρ h)
  cases typed with
  | const checked rigid => exact False.elim logical
  | selfInst v a => exact builtSelfInst (num v) (facts a).1 (facts a).2.1
  | old v hv use => exact False.elim logical
  | k a b => exact builtK (facts a).1 (facts b).1
  | s a b c => exact builtS (facts a).1 (facts b).1 (facts c).1
  | c a b => exact builtC (facts a).1 (facts b).1
  | dist x a b fresh =>
    exact builtDist (num x) (facts a).1 (facts b).1 ((facts a).2.2 x fresh)
  | mp left right => exact False.elim logical
  | gen x prev => exact False.elim logical

end LTF.EXPORT.Logical

#print axioms LTF.EXPORT.Logical.ticketNamed
#print axioms LTF.EXPORT.Logical.logicalRows
