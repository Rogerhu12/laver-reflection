import LTF.UG3.ImageTests
import LTF.UG3.OmegaTests
import LTF.UG3.TruthBound
import LTF.UG3.LevelTest

/-! All three ambient levels carry the same witness for omega.
    At the upper level the named index lies strictly between gamma
    and the endpoint given by the representative. -/
namespace LTF.UG3.Small.Ambient
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D i)
open Natural (includes)
open Interpolation (condition opened)
open Narrow (fresh)
set_option maxRecDepth 8192

def above := OpenB.read (B.EmbeddingFormula.aboveOmega (201 : Fin 202))
def stage (r a : Nat) := ((conj OpenB.low OpenB.domainStage).change 1 a).change 3 r
def region (r a : Nat) := conj (stage r a) (above.change 201 a)

private def ascend : Tree (all 50 (imp (includes 27) (imp (mem 27 50)
    (imp (Endpoint.trans 50) (includes 50))))) := by
  let Γ := [Endpoint.trans 50,mem 27 50,includes 27]
  have t : Seq Γ (Endpoint.trans 50) := Seq.top
  have u : Seq Γ (imp (mem 27 50) (all 41 (imp (mem 41 27) (mem 41 50)))) :=
    t.inst 27 (by decide)
  have d : Seq Γ (imp (mem 3 27) (mem 3 50)) := (u.mp Seq.top.weak).inst 3 (by decide)
  have v : Seq Γ (includes 50) := by
    have h : Seq Γ (includes 27) := Seq.top.weak.weak
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    exact Seq.witness 3 (Seq.pair (d.weak.mp Seq.top.first) Seq.top.second)
  exact .generalize 50 v.intro.intro.intro.proof

private def lowerOmega : Rule layered (includes 27) := by
  have l : Seq [layered] layered := Seq.top
  have x : Seq [layered] (OpenB.read (B.EmbeddingFormula.aboveOmega (27 : Fin 100))) :=
    l.second.first.second.first
  have z : Seq [layered] (includes 27) := Three.alpha x (by decide +kernel)
  exact z.intro.proof

def lower : Rule layered (region D 27) := by
  have l : Seq [layered] layered := Seq.top
  have x := (Seq.mp.liftTree Square.fromLayered).mp l
  have y : Seq [layered] (above.change 201 27) :=
    Three.alpha l.second.first.second.first (by decide +kernel)
  exact (Seq.pair x y).intro.proof

def larger : Rule layered (region 91 90) := by
  have l : Seq [layered] layered := Seq.top
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  have s : Seq [layered] src := Seq.pair l.second.first.second.second l.second.second.second.first
  have a : Seq [layered] (stage 91 90) := Three.alpha s (by decide +kernel)
  have b : Seq [layered] (mem 27 90) :=
    l.first.second.second.second.second.second.second.second.second.first
  have m : Seq [layered] (Endpoint.trans 90) := Three.alpha s.first.first.first (by decide)
  have h : Seq [layered] (imp (includes 27) (imp (mem 27 90)
      (imp (Endpoint.trans 90) (includes 90)))) := (Seq.mp.liftTree ascend).inst 90 (by decide)
  have z := ((h.mp ((Seq.mp.liftTree lowerOmega).mp l)).mp b).mp m
  have y : Seq [layered] (above.change 201 90) := Three.alpha z (by decide +kernel)
  exact (Seq.pair a y).intro.proof

private def index : Rule opened (imp condition (mem 27 1)) := by
  let Γ := [condition,opened]
  have o : Seq Γ opened := Seq.top.weak
  have c : Seq Γ condition := Seq.top
  have t := ((Seq.mp.liftTree Interpolation.boundAtSource).mp o).mp
    ((Seq.mp.liftTree Interpolation.sendsOrdinals).mp o)
  have m : Seq Γ (imp (Interpolation.earlier 116 i) (mem i 1)) :=
    (t.inst 116 (by decide)).inst i (by decide)
  have a := m.mp (Seq.pair c.first.first c.second.second.first.second.first.first)
  have z : Seq Γ Interpolation.targetTrans := o.second.second.first.second.second.second.second.first
  have b : Seq Γ (imp (mem i 1) (all 2 (imp (mem 2 i) (mem 2 1)))) := z.inst i (by decide)
  have w : Seq Γ (imp (mem 27 i) (mem 27 1)) := (b.mp a).inst 27 (by decide)
  exact (w.mp c.second.second.second).intro.intro.proof

def upper : Rule opened (imp condition (region 107 1)) := by
  let Γ := [condition,opened]
  have o : Seq Γ opened := Seq.top.weak
  have l := ((Seq.mp.liftTree ticketCarrier).mp o.first).first.first.first.first
  have b := ((Seq.mp.liftTree index).mp o).mp Seq.top
  have v : Seq Γ (valid 108 1) := o.second.second.first.second.second.second.first.first
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (1 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (1 : Fin 120) 107))
  have s : Seq Γ src := Seq.pair v.second.first v.second.second.first
  have a : Seq Γ (stage 107 1) := Three.alpha s (by decide +kernel)
  have m : Seq Γ (Endpoint.trans 1) := Three.alpha s.first.first.first (by decide)
  have h : Seq Γ (imp (includes 27) (imp (mem 27 1)
      (imp (Endpoint.trans 1) (includes 1)))) := (Seq.mp.liftTree ascend).inst 1 (by decide)
  have z := ((h.mp ((Seq.mp.liftTree lowerOmega).mp l)).mp b).mp m
  have y : Seq Γ (above.change 201 1) := Three.alpha z (by decide +kernel)
  exact (Seq.pair a y).intro.intro.proof

end LTF.UG3.Small.Ambient
