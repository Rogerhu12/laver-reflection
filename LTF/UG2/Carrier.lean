import LTF.UG2.Separate
import LTF.UG2.Fibres
import LTF.UG2.GeneratorTraces
import LTF.UG2.Layers

/-! G09. Bound clean traces independently of the choice of representative.
Only after forming the carrier and height relation do we bind all five sets. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (A H I)
open Height (clean describes D)
open Stage (elt g)
open Relation (fresh)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace Carrier

private def predicate (x : Nat) := conj (clean x)
  (ex 111 (conj (mem 111 Height.pool) (describes D x 111)))
private def separated := all 110 (iff (elt 110) (conj (mem 110 62) (predicate 110)))
private def layersAt := Bounds.layers 30 60 61 62

private def separate : Tree (ex Stage.carrier separated) := by
  -- The schema's free test variable is 0. Move the internal
  -- cleanliness binder away from 0 before instantiating Separation.
  let p := conj (all 55 (imp (mem 55 0) (Height.keep 55)))
    (ex 111 (conj (mem 111 Height.pool) (describes D 0 111)))
  have a := Separate.atNames p 62 Stage.carrier (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let m := Separate.test p 62 Stage.carrier
  have d : Seq [m] m := Seq.top
  have v : Seq [m] (iff (elt 110) (conj (mem 110 62)
      (conj (all 55 (imp (mem 55 110) (Height.keep 55)))
        (ex 111 (conj (mem 111 Height.pool) (describes D 110 111)))))) :=
    d.inst 110 (by decide)
  have r : Seq [m] separated :=
    Alpha.convert (Seq.gen 110 v (fresh (by decide))) (by decide)
  exact (Stage.liftEx Stage.carrier r.intro.proof).mp a

private def caps : Tree (ex 60 (ex 61 (ex 62 layersAt))) := by
  have a : Seq [] (all 60 (ex 61 (ex 62 (ex 63 (Bounds.layers 60 61 62 63))))) :=
    ⟨.generalize 60 Bounds.tower⟩
  exact (Alpha.convert (a.inst 30 (by decide))
    (q := ex 60 (ex 61 (ex 62 layersAt))) (by decide)).proof

private def classify : Seq [separated,layersAt] traces := by
  have d : Seq [separated,layersAt] separated := Seq.top
  have a : Seq [separated,layersAt] layersAt := Seq.top.weak
  have b : Seq [separated,layersAt] (imp (clean 110) (mem 110 62)) :=
    ((Seq.mp.liftTree Bounds.cleanBound).mp a).inst 110 (by decide)
  apply Seq.gen 110 _ (fresh (by decide))
  exact Seq.pair (Seq.intro (d.spec.first.weak.mp Seq.top).second)
    (Seq.intro (d.spec.second.weak.mp (Seq.pair (b.weak.mp Seq.top.first) Seq.top)))

def collect : Tree (ex Stage.carrier traces) := by
  have k : Seq [layersAt] (ex Stage.carrier traces) :=
    Seq.obtainEx (Seq.mp.liftTree separate) (Seq.witness Stage.carrier classify)
      (fresh (by decide)) (by decide)
  exact (Height.unpack [60,61,62] k (by decide)).intro.proof.mp caps

private def bundle := conj traces (conj fibres (conj (succAt 90 A) generators))
private def slots := [Stage.carrier,H,A,I,g]
private def inputs := [fibres,succAt 90 A,traces,Fibres.allOutputs]

private def finish : Seq [generators,fibres,succAt 90 A,traces,Fibres.allOutputs]
    (Height.block slots bundle) := by
  have d : Seq (generators::inputs) traces := Seq.top.weak.weak.weak
  have f : Seq (generators::inputs) fibres := Seq.top.weak
  have a : Seq (generators::inputs) (succAt 90 A) := Seq.top.weak.weak
  exact Seq.witness Stage.carrier (Seq.witness H (Seq.witness A (Seq.witness I
    (Seq.witness g (Seq.pair d (Seq.pair f (Seq.pair a Seq.top)))))))

private def generate : Rule Fibres.allOutputs (Height.block slots bundle) := by
  have d : Seq [Fibres.allOutputs] (Height.block slots bundle) := by
    apply Seq.obtainEx (Seq.mp.liftTree collect) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree Fibres.successor) _ (fresh (by decide)) (by decide)
    let Γ := [succAt 90 A,traces,Fibres.allOutputs]
    have h : Seq Γ Fibres.source := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
    apply Seq.obtainEx ((Seq.mp.liftTree Fibres.collect).mp h) _ (fresh (by decide)) (by decide)
    exact (Height.unpack [I,g] finish (by decide)).intro.mp (Seq.mp.liftTree GeneratorTraces.both)
  exact d.intro.proof

/-- Only this last step sees the original, unmodified frame. -/
def assemble : Rule poolData (Height.block slots carrierData) := by
  have h : Seq [poolData] poolData := Seq.top
  have e := (Seq.mp.liftTree generate).mp ((Seq.mp.liftTree Fibres.bounds).mp h.second)
  have d : Seq [bundle,poolData] (Height.block slots carrierData) :=
    Seq.witness Stage.carrier (Seq.witness H (Seq.witness A (Seq.witness I
      (Seq.witness g (Seq.pair h.weak Seq.top)))))
  exact ((Height.unpack slots d (by decide)).intro.mp e).intro.proof

end Carrier

def carrier : Rule poolData (Height.block [Stage.carrier,H,A,I,g] carrierData) :=
  Carrier.assemble

end LTF.UG2
