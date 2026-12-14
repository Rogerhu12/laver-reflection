import LTF.I.SignTransport

namespace LTF.I.EndUse
open Laver.Arith (Term Form Proof)
open A.Model ReadSplit
open LTF.F.Internal
open LTF.F.Joint.Decode (semanticCtx)
open Endpoint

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

#check ordinaryStart
#print axioms ordinaryStart
#check useAtH5
#print axioms useAtH5

end LTF.I.EndUse
