import LTF.I.SignPositive

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open Endpoint

theorem transfer (trials : AtTrials) :
    Proof (A.Outer.truth input (.num 0) :: ordinaryCtx Signs.truth) Uniform := by
  apply I.consequence
  intro N _ _ ρ hs
  have ctx : SatCtx ρ (ordinaryCtx Signs.truth) := fun _ h => hs _ (.tail _ h)
  have t : sat ρ (A.Outer.truth input (.num 0)) := hs _ (.head _)
  exact atNames ρ (positiveAt trials ρ ctx t)

#check transfer
#print axioms transfer

end LTF.I.EndUse
