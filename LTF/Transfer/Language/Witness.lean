import LTF.Transfer.Language.Bind
import LTF.Transfer.Language.Program
import LTF.Transfer.Language.Total

/-! The substitution tape and the translation use exactly the same
residual matrix and sentence code. Only parameters above the designated
slots have been replaced by numerals. -/
namespace LTF.Transfer.Language
open LTF.A.Model hiding slot
open LTF.B.FromTape.Translate.Language
open LTF.GROWTH
open LaverReflection (slot)
variable {M : Type} [Ops M] [IsPA M] {l a p r : M}

theorem sentenceAnswer (h : Formed (pair (num 2) r) (num 0)) :
    ∃ q, Answer (num 0) (sentenceCode r) q := by
  have b := formed h
  rw [numeral 1,numeral 0] at b
  exact unbounded (unbounded b (.inr rfl)) (.inl rfl)

theorem doubleAnswer (h : Formed (pair (num 3) r) (num 0)) :
    ∃ q, Answer (num 0) (doubleCode r) q := by
  have b := formed h
  rw [numeral 2,numeral 1,numeral 0] at b
  exact unbounded (unbounded (unbounded b (.inr rfl)) (.inr rfl)) (.inl rfl)

def Two (p a r q : M) :=
  Instantiated p a r ∧ Formed (pair (num 2) r) (num 0) ∧
    Sequence.E (env (sentenceCode r) q p a r) (binds (slot 0) (slot 2) (slot 3) (slot 4)) ∧
    Answer (num 0) (sentenceCode r) q ∧ Graph (sentenceCode r) q ∧
    ∀ u, Graph (sentenceCode r) u → q = u

def Three (p a r q : M) :=
  Instantiated₃ p a r ∧ Formed (pair (num 3) r) (num 0) ∧
    Sequence.E (env (doubleCode r) q p a r) (bindsThree (slot 0) (slot 2) (slot 3) (slot 4)) ∧
    Answer (num 0) (doubleCode r) q ∧ Graph (doubleCode r) q ∧
    ∀ u, Graph (doubleCode r) u → q = u

theorem two (ha : Drops a l (num 0)) (hp : Formed (pair (num 2) p) l) :
    ∃ r q, Two p a r q := by
  obtain ⟨r,c,h⟩ := instantiate ha hp
  obtain ⟨q,t⟩ := sentenceAnswer h
  exact ⟨r,q,c,h,twoTest _ c rfl,t,direct t,fun _ b =>
    LTF.B.FromTape.Translate.Language.unique t b⟩

theorem three (ha : Drops a l (num 0)) (hp : Formed (pair (num 3) p) l) :
    ∃ r q, Three p a r q := by
  obtain ⟨r,c,h⟩ := instantiate ha hp
  obtain ⟨q,t⟩ := doubleAnswer h
  exact ⟨r,q,c,h,threeTest _ c rfl,t,direct t,fun _ b =>
    LTF.B.FromTape.Translate.Language.unique t b⟩

theorem packed (e : M) :
    ∃ r q, Two (num (Record.code Machine.verifier)) (pair e (num 0)) r q :=
  two (programArgs e) programTwo

theorem original (e : M) :
    ∃ r q, Three (num (Unpacked.code Machine.verifier)) (pair e (num 0)) r q :=
  three (programArgs e) programThree

#print axioms two
#print axioms three
#print axioms packed
#print axioms original
end LTF.Transfer.Language
