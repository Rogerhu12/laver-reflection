import LTF.LA2.Stripped
import LTF.LA2.Diagonal
import LTF.LA2.Guards
import LTF.LA2.Pad
import LTF.LA2.Direct
import LTF.LA2.Suffix
import LTF.H.FromL1

/-! Exact H5 consumer checks. Absence of a bad local trial can also be
deduced from the full set of lower line and block sequents. In particular
the obstruction for a singleton suffix alone is not a countermodel of
the full sequent. -/
namespace LTF.LA2
open Laver.Arith
open LTF.Endpoint
open LTF.F.Internal
open LTF.F.Joint.Decode (atTrial semanticCtx)
open LTF.I.Lines (table valid interpreted)

set_option maxRecDepth 4096

#check (Remaining.logic : Remaining → Proof r.context
  (.imp (table r.truth).logic (valid r.truth)))
#check (necessary : r.Logical → Proof r.plan.localCtx (.neg endsInRefl))

#check (Scan.invalid : Proof [I.Lines.suffix,Scan.tag5,.ex L1.ZFStep.directLane]
  (.neg (valid r.truth)))
#check Guards.replacement
#check Guards.specialization
#check Guards.directDistribution
#check Scan.counterAt
#check Scan.sameClaim
#check Scan.equalityTrace
#check Scan.readDiagonal
#check (Scan.invalidAll : Proof [I.Lines.active,Scan.tag5] (.neg (valid r.truth)))
#check Pad.obstruct
#check Pad.refutation

theorem excludes (h : Remaining) :
    Proof r.plan.localCtx (.neg endsInRefl) := necessary h.logic

/-- Exact inputs from the other line and arithmetic block packages.
There is no logical rule in this record. -/
structure Other where
  zf : r.ZF
  high : Proof r.selected (r.level.inst I.Lines.Reading.height)
  down : r.Back
  mp : r.Apply
  gen : r.Generalize
  beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block)
  one : Proof (semanticCtx Signs.truth) (Block.openBinder block)
  endAt : Proof (semanticCtx Signs.truth) (Block.matrix block)

theorem other (h : Remaining) : Other := {
  zf := h.zf
  high := r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) h.domain
    (E.Coded.decision _) h.forward h.reverse (unitRow h.domain h.window)
    h.trim upward h.inc h.inv h.top
  down := h.down
  mp := h.mp
  gen := h.gen
  beginning := h.beginning
  one := h.one
  endAt := h.endAt
}

def impossible : Form 6 := .neg (.eq (.num 0) (.num 0))

/-- Cost of an argument that would exclude logical lines by eliminating
the whole local context. The reverse direction uses no other package. -/
theorem exactCost (h : Other) : r.Logical ↔ Proof r.plan.localCtx impossible := by
  constructor
  · intro log
    have casesAt : (table r.truth).Local r.plan.localCtx :=
      ⟨I.Lines.base _ _,I.Lines.dispatch _ _ B.classify,log,h.zf,
        r.instanceE h.high h.down FromL1.atBase,h.mp,h.gen,I.Lines.append _ _⟩
    have interp : Proof r.plan.localCtx (interpreted r.truth) :=
      I.Lines.conclude (p := r.plan) (truth := r.truth) ((table r.truth).allLines casesAt)
    have readout : Proof (interpreted r.truth :: r.plan.localCtx) (Finite.data I.datum) :=
      atTrial candidate extra block Signs.truth Signs.level h.beginning h.one h.endAt
    have data := (Proof.intro readout).mp interp
    have hit : Proof r.plan.localCtx I.datum.hit.lift := D.Internal.repack data
    have prior : Proof r.plan.localCtx (I.datum.finalAt r.plan.schedule.diagram).lift :=
      .hyp (.tail _ (.head _))
    exact .reductio (hit.more _) (prior.snd.fst.snd.more _)
  · intro bad
    have h' : Proof r.context impossible.lift := (A.Outer.wk bad).more _
    exact .reductio (q := .eq (.num 0) (.num 0)) (.refl _) (h'.more _)

#print axioms excludes
#print axioms exactCost
end LTF.LA2
