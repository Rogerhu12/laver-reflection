import LTF.RULES.OnePoint
import LTF.LA2.Catalogue

/-! The seven original raw logical cases, the original fixed logical
catalogue, modus ponens and generalization in the actual internal
one-point interpretation. No standard-formula or finite-depth hypothesis
is imposed on an input code. -/
namespace LTF.RULES.OnePoint
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.H6.Diagonal (atom)
open LTF.LA2.Checker (WF Safe Subst Cases)

variable {M : Type} [Ops M] [IsPA M]

theorem k (a b : M) : Holds (atom 3 a (atom 3 b a)) :=
  (implication ..).mpr (fun ha => (implication ..).mpr (fun _ => ha))

theorem s (a b c : M) :
    Holds (atom 3 (atom 3 a (atom 3 b c)) (atom 3 (atom 3 a b) (atom 3 a c))) := by
  apply (implication ..).mpr
  intro first
  apply (implication ..).mpr
  intro second
  apply (implication ..).mpr
  intro ha
  exact mp (mp first ha) (mp second ha)

theorem contraposition (a b : M) :
    Holds (atom 3 (atom 3 (Choice.negCode b) (Choice.negCode a)) (atom 3 a b)) := by
  classical
  apply (implication ..).mpr
  intro arrow
  apply (implication ..).mpr
  intro ha
  apply Classical.byContradiction
  intro no
  exact (negative a).mp (mp arrow ((negative b).mpr no)) ha

theorem self (x a : M) : Holds (atom 3 (atom 4 x a) a) :=
  (implication ..).mpr (universal x a).mp

theorem instantiate {x y a d : M} (wf : WF a) (run : Subst x y a d) :
    Holds (atom 3 (atom 4 x a) d) :=
  (implication ..).mpr (fun h => (substitution wf run).mp ((universal ..).mp h))

theorem distribution (x a b : M) :
    Holds (atom 3 (atom 4 x (atom 3 a b)) (atom 3 a (atom 4 x b))) := by
  apply (implication ..).mpr
  intro h
  apply (implication ..).mpr
  intro ha
  exact universalIntro x (mp ((universal ..).mp h) ha)

theorem replacement {x y a d : M} (wf : WF a) (run : Subst x y a d) :
    Holds (atom 3 (atom 0 x y) (atom 3 a d)) :=
  (implication ..).mpr (fun _ =>
    (implication ..).mpr (substitution wf run).mp)

/-- The full actual raw checker, including nonstandard formula and
substitution codes. Safety remains present in Cases, although the
one-point substitution lemma needs only formation. -/
theorem logicalCases {origin out : M} (checked : Cases origin out) : Holds out := by
  cases checked with
  | k a b _ _ => exact k a b
  | s a b c _ _ _ => exact s a b c
  | contra a b _ _ => exact contraposition a b
  | inst x y a d wf _ run => exact instantiate wf run
  | dist x a b _ _ _ => exact distribution x a b
  | refl x => exact equality x x
  | repl x y a d wf _ run => exact replacement wf run

theorem rawLogical {origin out : M}
    (run : Runs B.Raw.logical (pair origin out) (num 1)) : Holds out :=
  logicalCases (LTF.LA2.Checker.splitLogical run)

/-- Fixed template expansion is handled at its original arbitrary
register values; it is not restricted to compiled standard numerals. -/
theorem built {origin out : M} (checked : LTF.LA2.Catalogue.Built origin out) :
    Holds out := by
  cases checked with
  | k a b => exact k a b
  | s a b c => exact s a b c
  | contra a b => exact contraposition a b
  | selfInst x a => exact self x a
  | dist rho x a b _ =>
    change Holds (atom 3
      (atom 4 (num x) (atom 3
        (val rho (B.Internal.expr B.Internal.Circuit.regs a))
        (val rho (B.Internal.expr B.Internal.Circuit.regs b))))
      (atom 3 (val rho (B.Internal.expr B.Internal.Circuit.regs a))
        (atom 4 (num x) (val rho (B.Internal.expr B.Internal.Circuit.regs b)))))
    exact distribution _ _ _

/-- The unchanged accepted suffix and its unchanged logical origin
are used. This consumes all channels of the original checker. -/
theorem acceptedLogical (rho : Fin 8 → M)
    (checked : sat rho (B.prfAt (.var 1) (.var 0)))
    {a tail tag args : M} (logical : lt tag (num 7))
    (shape : rho 1 = row a (one 0 (pair tag args)) tail) : Holds (rho 0) := by
  obtain ⟨_,run | template⟩ := LTF.LA2.Catalogue.source rho checked a tail tag args logical shape
  · exact rawLogical run
  · exact built template

#print axioms logicalCases
#print axioms rawLogical
#print axioms built
#print axioms acceptedLogical
end LTF.RULES.OnePoint
