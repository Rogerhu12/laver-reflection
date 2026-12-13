import LTF.C.LocalProduct
import LTF.C.HeightInduction

/-! Eliminate height witnesses before asking for the arithmetic argument.
The remaining assumption on multiplication is expressed entirely in the
language of sets of elements of the carrier. -/
namespace LTF.C.Hilbert.Reduction
open Formula
open Stage (elt g total units ld links)
open Statement (inductiveAtZero outputStep specializes contract backwards)
open HeightInduction (inductionOnSets)

def core := conj (conj (elt Descent.I) (elt g)) (conj total (conj units ld))
def powers := conj links (conj Orbit.indices (conj Orbit.recurrence Right.powers))
def positive := conj (inductiveAtZero.change 0 1)
  (conj (Orbit.atUnit 1) (all 2 (imp (mem 2 1) (neg (Orbit.atUnit 2)))))
def data := conj inductiveAtZero (conj core (conj inductionOnSets
  (conj powers (conj (ex 1 positive) Stage.nonzero))))
def output := Stage.bind data 58

private def discardBound : Tree (imp Orbit.naturalReturn (ex 1 positive)) := by
  let p := conj (inductiveAtZero.change 0 1) Orbit.earliest
  have h : Seq [p] p := Seq.top
  exact Stage.liftEx 1 (Seq.pair h.first (Seq.pair h.second.first.second
    h.second.second)).intro.proof

def discard : Tree (imp Stage.finiteData data) := by
  have h : Seq [Stage.finiteData] Stage.finiteData := Seq.top
  have b := h.second.first
  have a := b.first
  have m := a.second.second
  have c : Seq [Stage.finiteData] core :=
    Seq.pair a.first (Seq.pair a.second.first (Seq.pair m.first m.second.first))
  have l := b.second.second.first
  have bounds : Seq [Stage.finiteData] HeightInduction.bounds :=
    Seq.pair a.second.first (Seq.pair l.first
      (Seq.pair m.second.second h.second.second.first))
  have ind := (Seq.mp.liftTree HeightInduction.derive).mp bounds
  have pow : Seq [Stage.finiteData] powers :=
    Seq.pair b.second.first (Seq.pair l.second.first
      (Seq.pair l.second.second.second.second.first b.second.second.second))
  have z := h.second.second.second
  have ret := (Seq.mp.liftTree discardBound).mp z.first
  exact (Seq.pair h.first (Seq.pair c (Seq.pair ind
    (Seq.pair pow (Seq.pair ret z.second))))).intro.proof

def forget : Tree (imp Stage.output output) := Stage.liftBind discard 58

def reduce : Tree (imp LocalProduct.input output) := by
  have d : Seq [LocalProduct.input] Stage.output :=
    (Seq.mp.liftTree LocalProduct.reduce).mp Seq.top
  exact ((Seq.mp.liftTree forget).mp d).intro.proof

def combine {E S : Formula} (e : E.occurs 1 = false) (s : S.occurs 1 = false) :
    Tree (imp (specializes E (backwards LocalProduct.input))
      (imp (outputStep output S) (contract E S))) := by
  let r := specializes E (backwards LocalProduct.input)
  let Γ := [outputStep output S,r]
  have a : Seq Γ r := Seq.top.weak
  have b : Seq Γ (outputStep output S) := Seq.top
  have fr : Fresh 0 Γ := by simp [Fresh,Γ,r,outputStep,specializes,occurs]
  have c : Seq Γ (outputStep Stage.output S) := by
    apply Seq.gen 0 _ fr
    apply Seq.intro
    apply Seq.intro
    exact (b.spec.weak.mp Seq.top).weak.mp ((Seq.mp.liftTree forget).mp Seq.top)
  exact (((Seq.mp.liftTree (LocalProduct.combine e s)).mp a).mp c).intro.intro.proof

end LTF.C.Hilbert.Reduction
