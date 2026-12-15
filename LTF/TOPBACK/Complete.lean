import LTF.TOPBACK.Band
import LTF.TOPBACK.Formulas
import LTF.TOPBACK.Tape

/-! Combine the three cuts, the one ambient action, its restricted
graph and the track. The resulting instances use the certificate's
own code and are reflected to the lower world before tape soundness. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]
open LTF.DESCENT (World Elementary)
open LTF.B.HeadCheck (Runs)
variable [IsPA M] {d m n q u : M} {w : World M X}

open LTF.I.References (Checked)
variable {h : X → X} {K V W e : X} {A : M → X → Prop}

namespace Front
variable (p : Front w d h K V W e A)
include p

theorem ready : Ready w d := by
  have g := house p.ambient
  have s : Carries w.mem h := standardLift p.shift
  have graph : GraphOf w.mem h e V := p.graph
  have seed := p.seedTV.zone p.seedClosed p.powers
  have src := p.sourceTV.zone p.sourceClosed p.powers
  have tgt := p.targetTV.zone p.targetClosed p.powers
  have kv := p.track.low _ (zero_le d) _ p.track.start
  obtain ⟨l,left⟩ := g.ordinals V
  obtain ⟨t,right⟩ := g.ordinals W
  obtain ⟨a,first,ord,small⟩ := seed.first g src s graph kv p.moved left
  have lower := src.limit g left kv
  have stage := src.stage g left
  have maps := graph.maps g s p.image
  have data := graph.data g s p.image
  have av := ((left a).mp first.1).1
  have above := g.movedAbove lower stage p.targetClosed p.inside maps data.action
    av first.1 first.2.2.1
  refine ⟨l,t,V,W,e,a,Band w.mem A,?_,p.track.orbit g src s graph left first ord small⟩
  exact ⟨lower,tgt.limit g right p.inside,above,src.order g tgt left right p.inside,
    stage,tgt.stage g right,maps,data⟩

theorem issued (bound : le m d) (run : Runs (B.Raw.instanceCode B.embedding) m q) :
    w.Valid q :=
  p.ready.valid p.ambient bound run

variable {Y : Type} {L : World M Y} {inc : Y → X}

theorem instances (lift : Elementary L w inc) : L.Instances d :=
  p.ready.instances p.ambient lift

theorem sound (lift : Elementary L w inc) (zf : L.ZF) (check : Checked d q) : L.Valid q :=
  p.ready.conclusion p.ambient lift zf check

end Front

#print axioms Front.ready
#print axioms Front.issued
#print axioms Front.instances
#print axioms Front.sound
end LTF.TOPBACK
