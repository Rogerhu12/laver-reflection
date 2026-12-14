import LTF.DESCENT.Schemes

/-!
Close the diagnostic inside the same PA proof calculus. The statement
refuted here is the premise accepted by Pieces.ZF.fixedCase. It has
no live segment or trial. This does not refute Pieces.ZF.Case.
-/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B (ZAx)

def unconditional (a : ZAx) : Form 0 :=
  Free.validF Tower.selector (.num 0) (.num a.form.code)

theorem rejects {a : ZAx} (n : ∀ (N : Type) [Ops N] [IsPA N], Refuted N a) :
    PA (.neg (unconditional a)) := by
  apply I.consequence
  intro N _ _ σ _ h
  exact n N ((Free.sat_valid σ Tower.selector (.num 0) (.num a.form.code)).mp h)

theorem noProof {a : ZAx} (n : PA (.neg (unconditional a))) :
    ¬ PA (unconditional a) := by
  intro yes
  have e : Laver.Arith.Holds empty [] := fun _ h => (List.not_mem_nil h).elim
  exact n.sound empty e (yes.sound empty e)

theorem unionPA : PA (.neg (unconditional .union)) := rejects noUnion
theorem powerPA : PA (.neg (unconditional .power)) := rejects noPower
theorem sepPA : PA (.neg (unconditional (.sep inhabitedMatrix))) := rejects noSeparation
theorem replPA : PA (.neg (unconditional (.repl nextMatrix))) := rejects noReplacement

theorem obstruction :
    (¬ PA (unconditional .union)) ∧ (¬ PA (unconditional .power)) ∧
    (¬ ∀ p, PA (unconditional (.sep p))) ∧
    (¬ ∀ p, PA (unconditional (.repl p))) :=
  ⟨noProof unionPA,noProof powerPA,fun h => noProof sepPA (h _),fun h => noProof replPA (h _)⟩

end LTF.DESCENT
