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

theorem transfer (trials : AtTrials) :
    Proof (A.Outer.truth input (.num 0) :: ordinaryCtx Signs.truth) Uniform := by
  apply I.consequence
  intro N _ _ ρ hs
  have ctx : SatCtx ρ (ordinaryCtx Signs.truth) := fun _ h => hs _ (.tail _ h)
  have t : sat ρ (A.Outer.truth input (.num 0)) := hs _ (.head _)
  have ord : sat ρ (A.Outer.bin Translate.ordinary input (.var 0)) :=
    ctx _ (.tail _ (.tail _ (.head _)))
  rw [Translate.Internal.truthAt] at t
  rw [Lines.binary] at ord
  apply atNames ρ
  intro u hu
  obtain ⟨v,hv,R,L,hd,hp⟩ := trials N ρ ctx u hu
  have yes := (Translate.Internal.satisfaction L hd.defined ord).mpr t
  exact ⟨v,hv,(hp (ρ 0)).mp yes⟩

def Chosen : Prop := Translate.Internal.Realizes (ordinaryCtx Signs.truth) (lifted Signs.truth)

theorem ordinaryStart (current : Chosen) (trials : AtTrials) :
    Proof (ordinaryCtx Signs.truth) (Block.beginBlock Endpoint.block).lift.lift :=
  beginOrdinary ((Proof.intro (transfer trials)).mp
    (ordinaryTruth Signs.truth (Translate.Internal.Realizes.interprets current)))

theorem beginning (current : Chosen) (trials : AtTrials) (fixed : PeriodStart) :
    Proof (semanticCtx Signs.truth) (Block.beginBlock Endpoint.block) :=
  casesAt Signs.truth _ (ordinaryStart current trials) fixed

theorem useAtH5 (current : Chosen) (trials : AtTrials) (fixed : PeriodStart)
    (one : Proof (semanticCtx Signs.truth) (Block.openBinder Endpoint.block)) : Endpoint.r.Read :=
  read (beginning current trials fixed) one

#check transfer
#print axioms transfer
#check ordinaryStart
#print axioms ordinaryStart
#check useAtH5
#print axioms useAtH5

end LTF.I.EndUse
