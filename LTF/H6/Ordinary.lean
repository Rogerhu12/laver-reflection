import LTF.H6.Beginning
import LTF.H6.OpenBinder
import LTF.H6.BlockMatrix
import LTF.H6.TimeLower

/-! Decode the ordinary translation at the actual H6 prefix.
The special translation is handled separately before entering this
derivation. No assumption about the length of the witness prefix
or the masks is added to the checker. -/
namespace LTF.H6.Bypass
open Laver.Arith
open LTF.A.Model
open LTF.F.Internal
open LTF.F.Joint
open LTF.F.Joint.Decode hiding truth
open LTF.I.Lines (interpreted)
open Binders (special)
open Time (localCtx longEnough histories labels finalAt)

set_option maxRecDepth 4096

def ordinary : Context 6 :=
  .neg special :: interpreted truth :: localCtx r.plan

theorem stamp :
    Proof (Block.compatible block graphs :: .neg special.lift.lift.lift :: semanticCtx truth)
      (Block.stamp graphs) := by
  apply Block.transfer block graphs F.Joint.order
  · exact ((Binders.start.more _).mp (.here _ _)).more _
  · exact (Binders.one.more _).more _
  · exact (Binders.endAt.more _).more _
  · exact .here _ _

theorem observe : Proof ordinary observations := by
  apply I.consequence
  intro N _ _ ρ ctx
  let p := r.plan
  have c : SatCtx ρ (localCtx p) := pop (pop ctx)
  have len := longEnough p ρ c
  have pos := lt_of_le_of_lt (zero_le _) len
  have ok : sat ρ (Valuation.numeric (groups test)) := c _ (.head _)
  rw [Valuation.numeric,sat_ex] at ok
  obtain ⟨u,loaded⟩ := ok
  have hist := histories test ρ u loaded len
  have lab := labels test ρ u loaded len
  obtain ⟨B,p₀,v,t,m,mask,b,hc,hz,seen,checked⟩ := profile test ρ u loaded pos
  have compatible := linkAt extra block ρ u t m loaded pos b
  have interp : sat ρ (interpreted truth) := ctx _ (.tail _ (.head _))
  have accepted : sat ρ I.datum.accepted.lift.lift.lift := c _ (.tail _ (.tail _ (.head _)))
  have h : SatCtx (ext m (ext t (ext u ρ))) (semanticCtx truth) := by
    apply SatCtx.cons
    · apply SatCtx.cons
      · apply SatCtx.cons
        · exact fun _ h => (List.not_mem_nil h).elim
        · rw [sat_lift,sat_lift,sat_lift]
          exact accepted
      · rw [sat_lift,sat_lift,sat_lift]
        exact interp
    · exact b
  have regular : sat (ext m (ext t (ext u ρ))) (.neg special.lift.lift.lift) := by
    rw [sat,sat_lift,sat_lift,sat_lift]
    exact ctx _ (.head _)
  have yes := bitAt ρ u t m B p₀ v mask
    (soundCtx stamp _ ((h.cons regular).cons compatible))
  rw [observations,Packet.reads,sat_and,sat_and]
  refine ⟨?_,hist,lab⟩
  simp only [Cells.evidence,sat_ex,sat_and,signAt,sat,Paths.get,sat_sub,
    tableAt,val]
  exact ⟨B,p₀,v,t,m,b,hc,hz,seen,yes,checked⟩

theorem decodeTrial : Proof ordinary (Finite.data I.datum) := by
  have check : Proof (localCtx r.plan) I.datum.trial.lift := (finalAt r.plan).snd.fst.fst
  apply I.consequence
  intro N _ _ ρ ctx
  have withTrial : SatCtx ρ [I.datum.trial.lift] :=
    SatCtx.cons (fun _ h => (List.not_mem_nil h).elim) (soundCtx check ρ (pop (pop ctx)))
  exact soundCtx readSame ρ (withTrial.cons (soundCtx observe ρ ctx))

#print axioms stamp
#print axioms observe
#print axioms decodeTrial
end LTF.H6.Bypass