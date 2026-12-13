import LTF.LT3.Templates

/-!
T13–T19 for the fixed Endpoint levels. Every statement here holds
over an arbitrary context Δ, independently of the rank hypotheses.

The distinction between PA equality of labels and the interpreted
equality is essential. LT3.noEq and LT3.noMem exclude both interpreted
atoms. In particular, the language has no members, so constructor
closure, the five Tarski clauses and comparison on that language
have empty antecedents. The proof of agreement still supplies the
transported assignment before the formula quantifier.
-/
namespace LTF.LT2
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.B.EmbeddingFormula
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

/-- PA slots are S₁, S₀, FmSet, n, e, W, V, r', l, K, ...
The three labels are fixed functions of the same free width. -/
def trace : Form 18 :=
  .and (.eq (.var 2) (.var 3))
    (.and (.eq (.var 1) (.add (.var 2) (.num 1)))
      (.eq (.var 0) (.add (.var 1) (.num 1))))

def theta (Δ : Context 14) : Context 15 := Top.width a :: raiseCtx Δ
def xi (Δ : Context 14) : Context 18 := trace :: Top.raised (theta Δ) 3

variable {Δ : Context 14}

theorem t13 : Proof (theta Δ) (hide 15 3 trace) := by
  apply I.consequence
  intro M _ _ ρ _
  simp only [hide, sat_ex, trace, sat_and]
  exact ⟨ρ 0, S (ρ 0), S (S (ρ 0)), rfl, rfl, rfl⟩

/-- All labels are in the upper domain. This stronger form is
independent of the trace, including when the width is nonstandard. -/
theorem upperAt (k : Nat) (i : Fin (8+k)) {Γ : Context (8+k)} :
    Proof Γ (Rows.un k a.upper i) :=
  I.consequence fun _ _ _ ρ _ => LT3.typed k ρ i

theorem typed {Γ : Context 18} : Proof Γ (Top.typedTables a) :=
  .pair (upperAt 10 2) (.pair (upperAt 10 1) (upperAt 10 0))

theorem t14 : Proof (xi Δ) (Top.typedTables a) := typed

/-- Constructor closure and leastness for the very same FmSet. -/
theorem languageAt {Γ : Context 18} : Proof Γ (Top.syntaxSet a) :=
  LT3.partYes (j := 10) (language 6 7) rfl

theorem t15 : Proof (xi Δ) (Top.syntaxSet a) := languageAt

/-- The pair-domain condition and all five clauses, with an arbitrary
structure and satisfaction label. Neither the width nor FmSet changes. -/
theorem tarskiAt {Γ : Context 18} (v s : Fin 10) :
    Proof Γ (Top.part a 10 (tarski 6 v 7 s)) :=
  LT3.partYes (j := 10) (tarski 6 v 7 s) rfl

theorem t16 : Proof (xi Δ) (Top.sourceTable a) := tarskiAt 3 8
theorem t17 : Proof (xi Δ) (Top.targetTable a) := tarskiAt 4 9

section Tuple
open LTF.B.ArithGraph

/-- The body under both tuple binders. The source name is 10 and
the target name is 11. Formula name 12 is bound inside their scope. -/
def tuple : Scoped 12 :=
  conj (mapsTo 11 6 4) (conj (transports 5 6 10 11)
    (univ (arr (mem 12 7) (equivF (entry 8 12 10) (entry 9 12 11)))))

theorem agreementBody :
    (agreement (m := 10) 5 6 3 4 7 8 9).body =
      .all 10 (.imp (mapsTo (m := 11) 10 6 3).body
        (.neg (.all 11 (.neg tuple.body)))) := rfl

/-- Use the source PA label itself for t. Its upper guard is
available, and the *whole* remaining conjunction is true there. -/
private theorem sameLabel {Γ : Context 18} (σ : Nat → Fin 18) (pre post : B.Fm)
    (ok : LT3.erase post = true) :
    Proof Γ (Top.interpret a 10 σ
      (.all 10 (.imp pre (.neg (.all 11 (.neg post)))))) := by
  apply I.consequence
  intro M _ _ ρ _
  rw [Top.interpret, sat]
  intro s _
  rw [Top.interpret, sat]
  intro _
  rw [Top.interpret, sat, Top.interpret, sat]
  intro bad
  have against := bad s (LT3.typed 12 (ext s (ext s ρ)) 0)
  rw [Top.interpret, sat] at against
  let τ : Nat → Fin 20 := fun i =>
    if i = 11 then 0 else (if i = 10 then (0 : Fin 19) else (σ i).succ).succ
  exact against ((LT3.interpretAt 12 (ext s (ext s ρ)) τ post).mpr ok)

theorem agreementAt {Γ : Context 18} : Proof Γ (Top.agrees a) := by
  unfold Top.agrees Top.part
  rw [agreementBody]
  exact sameLabel _ (mapsTo (m := 11) 10 6 3).body tuple.body rfl

end Tuple

theorem t18 : Proof (xi Δ) (Top.agrees a) := agreementAt

/-- The projections below are all at the identical cut. -/
theorem tableProof (Δ : Context 14) : Top.TableProof a Δ :=
  ⟨trace, t13 (Δ := Δ), t14 (Δ := Δ), t15 (Δ := Δ),
    t16 (Δ := Δ), t17 (Δ := Δ), t18 (Δ := Δ)⟩

theorem t19 (Δ : Context 14) : Proof Δ (Top.transfer a) :=
  Top.elementaryPart a (tableProof Δ)

/-- The fixed tests accept every triple, even before using the
width hypothesis. This explains the scope of the transfer result. -/
theorem allTables : Proof [] (Top.tables a) :=
  .pair typed (.pair languageAt
    (.pair (tarskiAt 3 8) (.pair (tarskiAt 4 9) agreementAt)))

end LTF.LT2
