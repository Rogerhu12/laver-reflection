import LTF.TOP3.TrialPeriod
import LTF.TOP3.Schedule

/-! T3-R. The actual trial quantifiers are equivalent over PA to the
period sentence. A covered host uses just one specialization. -/
namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model
open LTF.D.Internal.Supply (trial slots)
variable {M : Type} [Ops M] [IsPA M] {z i k : M}

theorem trialPeriod (test : sat (ext z (ext i Fin.elim0)) trial)
    (hk : le k (S i)) : sat (ext k Fin.elim0) sigma := by
  obtain ⟨η,ok,e⟩ := F.Joint.Decode.unpack 2 31 slots.checked _ test
  have idx : η 32 = i := e 1
  rw [sigma,sat_ex]
  exact ⟨η 26,(sat_ex ..).mpr ⟨η 25,Trial.checkedPeriod η ok
    (show le k (S (η 32)) by rw [idx]; exact hk)⟩⟩

theorem hostPeriod (ρ : Fin 3 → M) (h : Host ρ) (hk : le k (S (val ρ H6.Time.count))) :
    sat (ext k Fin.elim0) sigma := by
  obtain ⟨u,hf⟩ := Host.failedAtCount _ h
  exact trialPeriod ((trialInputs ..).mp ((sat_and ..).mp hf).1) hk

theorem available_iff : AvailableTrials M ↔ sat (M := M) Fin.elim0 ltSentence := by
  constructor
  · intro h k
    obtain ⟨u,test⟩ := h k
    exact trialPeriod test (le_of_lt (lt_succ_self k))
  · intro h i
    exact (sat_ex ..).mp (sound D.supply (M := M) Fin.elim0 h i)

theorem trialSentence : PA (.iff (.all (.ex trial)) ltSentence) := by
  apply completeness
  intro N _ _
  rw [sat_iff]
  simp only [sat,sat_ex]
  exact available_iff (M := N)

theorem fails_iff (ρ : Fin 3 → M) :
    sat ρ I.datum.fails ↔ sat (M := M) Fin.elim0 ltSentence ∧ ¬ sat ρ I.datum.truth := by
  rw [failures,available_iff]

#print axioms hostPeriod
#print axioms trialSentence
#print axioms fails_iff
end LTF.TOP3.High
