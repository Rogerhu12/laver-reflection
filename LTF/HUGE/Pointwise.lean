import LTF.HUGE.Free
import LTF.HUGE.Completeness
import LTF.B.Sound

/-! The two remaining model arguments concern elements of the
model, with the successor graph of that very membership structure.
The assignment used for the last measurement in the reverse direction
is local. Its name 0 must not replace the original input of E. -/
namespace LTF.HUGE.Standard
open LTF.B (Fm IsSucc holds_iffF holds_orF holds_exF holds_andF)
open LTF.HUGE.Finite

variable {X : Type}
def EmbeddingAt (r : X → X → Prop) (x : X) := Fm.Holds r (fun _ => x) E
def MeasureAt (r : X → X → Prop) (x : X) := Fm.Holds r (fun _ => x) Hn

def SeedStatement : Prop :=
  ∀ (A : Type) (r : A → A → Prop), ZFC r → ∀ a b,
    IsSucc r a b → EmbeddingAt r b → MeasureAt r b
def CollapseStatement : Prop :=
  ∀ (A : Type) (r : A → A → Prop), ZFC r → ∀ a b c,
    IsSucc r a b → IsSucc r b c → MeasureAt r c → EmbeddingAt r a

variable {r : X → X → Prop} {s : Nat → X}

theorem readEmbedding : Fm.Holds r s E ↔ EmbeddingAt r (s 0) := by
  apply Fm.holds_congr
  intro i h
  by_cases e : i = 0
  · rw [e]
  rw [freeE i e] at h
  contradiction

theorem readMeasure : Fm.Holds r s Hn ↔ MeasureAt r (s 0) := by
  apply Fm.holds_congr
  intro i h
  by_cases e : i = 0
  · rw [e]
  rw [freeH i e] at h
  contradiction

theorem readSucc {i j : Nat} (a : i ≠ 2) (b : j ≠ 2) :
    Fm.Holds r s (succ i j) ↔ IsSucc r (s i) (s j) := by
  simp only [succ,Fm.Holds,holds_iffF,holds_orF,IsSucc,Fm.setAt,↓reduceIte,
    ite_eq_right a,ite_eq_right b]

theorem readBefore (x y : Nat) (p : Fm) :
    Fm.Holds r s (before x y p) ↔
      ∃ u, Fm.Holds r (Fm.setAt s x u) (succ y x) ∧ Fm.Holds r (Fm.setAt s x u) p := by
  simp only [before,holds_exF,holds_andF]

theorem seedMeaning (h : SeedStatement) : Valid seedClaim := by
  intro A m z e
  rw [seedClaim,Fm.Holds,readSucc (i := 1) (j := 0) (by decide) (by decide),Fm.Holds,readEmbedding,readMeasure]
  exact h A m z _ _

theorem collapseMeaning (h : CollapseStatement) : Valid collapseClaim := by
  intro A m z e
  rw [collapseClaim,Fm.Holds,readEmbedding,readBefore]
  rintro ⟨b,u,k⟩
  rw [readBefore] at k
  obtain ⟨c,t,w⟩ := k
  rw [readSucc (i := 0) (j := 1) (by decide) (by decide)] at u
  rw [readSucc (i := 1) (j := 0) (by decide) (by decide)] at t
  rw [readMeasure] at w
  simp [Fm.setAt] at u t w
  exact h A m z (e 0) b c u t w

theorem comparison (s : SeedStatement) (c : CollapseStatement) :
    Laver.Arith.PA (PureEquiv prfHuge Transfer.prfPlus) :=
  compareOfModels (seedMeaning s) (collapseMeaning c)

#print axioms seedMeaning
#print axioms collapseMeaning
#print axioms comparison
end LTF.HUGE.Standard
