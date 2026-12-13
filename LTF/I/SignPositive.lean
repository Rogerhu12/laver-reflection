import LTF.I.TrialAssignment

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open Endpoint

/-- The only assumption at another trial is an actual assignment
and an interpretation of its positive signs. Its reading covers all
set codes p at that assignment. There is no arithmetic-truth premise. -/
def AtTrials : Prop :=
  ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 11 → N),
    SatCtx ρ (ordinaryCtx Signs.truth) → ∀ u, sat (ext u (env ρ (ρ 0))) trialAt →
    ∃ v, sat (ext v (ext u (env ρ (ρ 0)))) legal ∧
      ∃ R : Translate.Internal.Reading N, Translate.Internal.Laws R ∧
        Translate.Internal.Coded R ∧
          ∀ p, R.closed p ↔ sat (ext v (ext u (env ρ p))) positive

/-- Recover a positive sign for the *original* output code at a new
trial. The assignment is chosen after seeing the challenged trial. -/
theorem positiveAt (trials : AtTrials) {M : Type} [Ops M] [IsPA M]
    (ρ : Fin 11 → M) (ctx : SatCtx ρ (ordinaryCtx Signs.truth))
    (t : sat ρ (A.Outer.truth input (.num 0))) (u : M)
    (hu : sat (ext u (env ρ (ρ 0))) trialAt) :
    ∃ v, sat (ext v (ext u (env ρ (ρ 0)))) legal ∧
      sat (ext v (ext u (env ρ (ρ 0)))) positive := by
  have ord : sat ρ (A.Outer.bin Translate.ordinary input (.var 0)) :=
    ctx _ (.tail _ (.tail _ (.head _)))
  rw [Translate.Internal.truthAt] at t
  rw [Lines.binary] at ord
  obtain ⟨v,hv,R,L,hd,hp⟩ := trials M ρ ctx u hu
  have yes := (Translate.Internal.satisfaction L hd.defined ord).mpr t
  exact ⟨v,hv,(hp (ρ 0)).mp yes⟩

#check positiveAt
#print axioms positiveAt

end LTF.I.EndUse
