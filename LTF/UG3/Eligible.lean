import LTF.UG3.RestrictEscape
import LTF.UG3.Cross
import LTF.UG3.Images

/-! Recover eligibility of the lifted graph from the elementary
    restriction to the small domain. The height compared to eta is
    the actual value K(gamma). -/
namespace LTF.UG3.Narrow
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D K gamma i j small)
open Descent (edge)
open Interpolation (opened imageBound)

set_option maxRecDepth 8192

def comparison := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
  (conj (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
    (conj (OpenB.read (B.EmbeddingFormula.elementary (108 : Fin 120) 30 107))
      (agrees K 108)))
def cut := ex 107 (ex 108 comparison)
def unique := all 109 (imp (edge K 27 109) (eq 109 106))
def localMap := all 106 (imp (edge K 27 106) (conj unique cut))
def reaches := all gamma (imp (mem gamma i) (ex 2 (conj (edge K gamma 2) (mem 2 j))))
def evidence := conj (Endpoint.trans i) (conj (mem K 84) (conj long localMap))
def bounds := all 42 (imp (mem 42 1) (mem 42 90))
private def base := conj levels (conj long (conj localMap (conj bounds Height.ordinalData)))
private def atGamma := conj (edge K 27 106) (mem 106 j)

private def estimate : Rule base (imp atGamma (le 106 90)) := by
  let Γ := [atGamma,base]
  have h : Seq Γ base := Seq.top.weak
  have v : Seq Γ atGamma := Seq.top
  have d := h.second.second.second.second
  have z := d.second.first.spec.spec.mp d.second.second.first
  have k : Seq Γ (imp (mem 106 j) (mem 106 1)) := (d.first.spec.mp z).inst 106 (by decide)
  have s : Seq Γ (imp (mem 106 1) (mem 106 90)) :=
    h.second.second.second.first.inst 106 (by decide)
  have f := s.mp (k.mp v.second)
  exact (Seq.intro (Seq.boom (q := eq 106 90) f.weak Seq.top)).intro.intro.proof

private def atCut : Rule base (imp atGamma (imp unique (imp comparison (eligible K)))) := by
  let Γ := [comparison,unique,atGamma,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak
  have d : Seq Γ atGamma := Seq.top.weak.weak
  have c : Seq Γ comparison := Seq.top
  have u : Seq Γ unique := Seq.top.weak
  have v := ((Seq.mp.liftTree estimate).mp h).mp d
  have t := (((Seq.mp.liftTree escape).mp h.first).mp h.second.first).mp c.second.second.second
  have w : Seq Γ (valid 108 106) := Seq.pair v
    (Seq.pair c.first (Seq.pair c.second.first (Seq.pair c.second.second.first t)))
  have m : Seq Γ (eligible K) := Seq.witness 106 (Seq.witness 107 (Seq.witness 108
    (Seq.pair w (Seq.pair c.second.second.second (Seq.pair d.first u)))))
  exact m.intro.intro.intro.intro.proof

private def intoPool : Rule base (eligible K) := by
  have h : Seq [base] base := Seq.top
  have o := h.second.second.second.second.second.second.second
  have d : Seq [base] (ex 106 atGamma) := Alpha.convert (o.second.spec.mp o.first) (by decide)
  have a : Seq [base] (eligible K) := by
    apply Seq.obtainEx d _ (fresh (by decide +kernel)) (by decide +kernel)
    have v : Seq [atGamma,base] atGamma := Seq.top
    have s := h.second.second.first.spec.weak.mp v.first
    have f := (((Seq.mp.liftTree atCut).mp h.weak).mp v).mp s.first
    exact (Height.unpack [107,108] (f.weak.mp Seq.top) (by decide +kernel)).intro.mp s.second
  exact a.intro.proof

def fromLift : Rule opened (imp Height.ordinalData (imp evidence (mem K Height.pool))) := by
  let Γ := [evidence,Height.ordinalData,opened]
  have o : Seq Γ opened := Seq.top.weak.weak
  have d : Seq Γ Height.ordinalData := Seq.top.weak
  have v : Seq Γ evidence := Seq.top
  have c := (Seq.mp.liftTree ticketCarrier).mp o.first
  have l : Seq Γ layered := c.first.first.first.first
  have t : Seq Γ (Endpoint.trans 27) := Alpha.convert l.second.first.first.first.first (by decide)
  have a := (Seq.mp.liftTree Interpolation.below).mp l
  have u : Seq Γ levels := Seq.pair t (Seq.pair v.first (Seq.pair d.second.second.second.first a))
  have b := (Seq.mp.liftTree Cross.included).mp (Seq.pair ((Seq.mp.liftTree Cross.frameOf).mp c)
    o.second.first.first)
  have w := (Seq.mp.liftTree intoPool).mp (Seq.pair u (Seq.pair v.second.second.first
    (Seq.pair v.second.second.second (Seq.pair b d))))
  have z : Seq Γ (iff (mem K Height.pool) (conj (mem K 84) (eligible K))) :=
    c.first.second.inst K (by decide +kernel)
  exact (z.second.mp (Seq.pair v.second.first w)).intro.intro.intro.proof

end LTF.UG3.Narrow
