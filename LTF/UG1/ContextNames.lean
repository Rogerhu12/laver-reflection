import LTF.UG1.FixedCore
import LTF.TRACE.Normalization

/-! Rename the fixed elementarity context without evaluating its full
normal form. Its only possible free coordinates are below six. The
structural normalization lemmas therefore reduce the comparison to six
equalities of natural numbers. -/
namespace LTF.UG1.ContextNames
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula

private def rename (ρ : Nat → Nat) (i n x : Nat) := if x = i then n else ρ x

def oldNames :=
  rename (rename (rename (rename (rename (rename (rename id 3 256) 4 257)
    5 258) 31 259) 32 260) 41 261) 42 262

def newNames (last : Nat) :=
  rename (rename (rename (rename (rename (rename (rename id 84 256) 85 257)
    86 258) 60 259) 61 260) 62 261) last 262

def relocated (p : Formula) := ((p.change 3 84).change 4 85).change 5 86

private theorem contextFree (v : Nat) (hv : 6 ≤ v) :
    Fixed.context.occurs v = false := by
  have h3 : v ≠ 3 := by omega
  have h4 : v ≠ 4 := by omega
  have a : (Endpoint.trans 3).occurs v = false := by
    by_cases h40 : v = 40 <;> by_cases h41 : v = 41 <;>
      simp [Endpoint.trans,occurs,h3,h40,h41]
  have b : (Endpoint.trans 4).occurs v = false := by
    by_cases h40 : v = 40 <;> by_cases h41 : v = 41 <;>
      simp [Endpoint.trans,occurs,h4,h40,h41]
  have c : OpenB.elementary.occurs v = false := by
    rw [OpenB.elementary,OpenB.read,← occurs_toB,roundtrip]
    exact (B.EmbeddingFormula.elementary (5 : Fin 6) 3 4).bounded v hv
  change ((Endpoint.trans 3).occurs v ||
    ((Endpoint.trans 4).occurs v || OpenB.elementary.occurs v)) = false
  rw [a,b,c]
  rfl

private def lowContext := Fixed.context.change 3 84
private def highContext := lowContext.change 4 85

private theorem lowSafe : Fixed.context.allowed 3 84 = true := by decide +kernel
private theorem highSafe : lowContext.allowed 4 85 = true := by decide +kernel
private theorem graphSafe : highContext.allowed 5 86 = true := by decide +kernel

private def graphNames (last : Nat) :=
  rename (newNames last) 5 (newNames last 86)
private def highNames (last : Nat) :=
  rename (graphNames last) 4 (graphNames last 85)
private def lowNames (last : Nat) :=
  rename (highNames last) 3 (highNames last 84)

private theorem normalizedReplacement (last : Nat) :
    FastAlpha.norm 263 (newNames last) (relocated Fixed.context) =
      FastAlpha.norm 263 (lowNames last) Fixed.context :=
  (FastAlpha.norm_change highContext 263 (newNames last) 5 86 graphSafe).trans
    ((FastAlpha.norm_change lowContext 263 (graphNames last) 4 85 highSafe).trans
      (FastAlpha.norm_change Fixed.context 263 (highNames last) 3 84 lowSafe))

private theorem sameBelow (last i : Nat) (h : last = 63 ∨ last = 64) (hi : i < 6) :
    oldNames i = lowNames last i := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl <;>
    rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

private theorem contextNames (last : Nat) (h : last = 63 ∨ last = 64) :
    FastAlpha.norm 263 oldNames Fixed.context =
      FastAlpha.norm 263 (newNames last) (relocated Fixed.context) := by
  have n : FastAlpha.norm 263 oldNames Fixed.context =
      FastAlpha.norm 263 (lowNames last) Fixed.context := by
    apply FastAlpha.norm_congr
    intro i hi
    by_cases small : i < 6
    · exact sameBelow last i h small
    · have absent := contextFree i (by omega)
      rw [absent] at hi
      cases hi
  exact n.trans (normalizedReplacement last).symm

theorem includeContext :
    FastAlpha.norm 263 oldNames Fixed.context =
      FastAlpha.norm 263 (newNames 63) (relocated Fixed.context) :=
  contextNames 63 (Or.inl rfl)

theorem stageContext :
    FastAlpha.norm 263 oldNames Fixed.context =
      FastAlpha.norm 263 (newNames 64) (relocated Fixed.context) :=
  contextNames 64 (Or.inr rfl)

#print axioms includeContext
#print axioms stageContext
end LTF.UG1.ContextNames
