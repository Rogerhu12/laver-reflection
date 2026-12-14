import LTF.I.TrialNames

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open Endpoint

variable {M : Type} [Ops M] [IsPA M]

omit [IsPA M] in
private theorem witness (η : Fin 11 → M) (t : Form 12) (b l p : Form 13)
    (hb : ∀ u v, sat (ext v (ext u η)) b)
    (hw : ∀ u, sat (ext u η) t → ∃ v, sat (ext v (ext u η)) l ∧ sat (ext v (ext u η)) p) :
    sat η (.all (.imp t (.ex (.and b (.and l p))))) := by
  intro u hu
  obtain ⟨v,hv,hp⟩ := hw u hu
  exact (sat_ex ..).mpr ⟨v,(sat_and ..).mpr ⟨hb u v,(sat_and ..).mpr ⟨hv,hp⟩⟩⟩

theorem atNames (ρ : Fin 11 → M)
    (hw : ∀ u, sat (ext u (env ρ (ρ 0))) trialAt → ∃ v,
      sat (ext v (ext u (env ρ (ρ 0)))) legal ∧
      sat (ext v (ext u (env ρ (ρ 0)))) positive) : sat ρ Uniform := by
  rw [Uniform,sat_sub,original,nameShape]
  exact witness _ trialAt binds legal positive (vacuous ρ) hw

#check atNames
#print axioms atNames

end LTF.I.EndUse
