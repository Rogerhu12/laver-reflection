import LTF.C.Readout.Bundle
import LTF.C.Readout.Double
import LTF.C.Readout.Injective
import LTF.C.Readout.Image

/-! The first return, the common column, the offset and the image of
the generator are witnessed under the original stage binders. -/
namespace LTF.C.Hilbert.Readout.Split
open LTF Formula
open Descent (edge)
open Orbit (Q)
open OrbitCover (le)
open Iterate (D)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def unique := all 4 (all 63 (all 64 (imp (D 4 63) (imp (D 4 64) (eq 63 64)))))
def labels := all 63 (all 64 (all 60 (imp (le 63 14) (imp (le 64 14)
  (imp (edge Q 63 60) (imp (edge Q 64 60) (eq 63 64)))))))

private def indices : Tree (imp Reduction.data (imp (First.limit 14) labels)) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  have g := ((Seq.mp.liftTree OrbitInjective.derive).mp d).intro.proof
  have f : Seq [] (imp Reduction.data (imp (First.limit 14) labels)) :=
    (Seq.mp.liftTree (Tree.generalize 1 g)).inst 14 (by decide)
  exact f.proof

private def ctx := [D 4 64,D 4 63,labels,Orbit.indices]

private def single : Seq ctx (eq 63 64) := by
  have f : Seq ctx Orbit.indices := Seq.top.weak.weak.weak
  have s : Seq ctx labels := Seq.top.weak.weak
  have a : Seq ctx (D 4 63) := Seq.top.weak
  have b : Seq ctx (D 4 64) := Seq.top
  have n : Seq ctx (iff (Iterate.nat 63) (ex 3 (edge Q 63 3))) := f.inst 63 (by decide)
  have x : Seq ctx (iff (edge Q 63 3) (Half.value 4 3)) := a.second.second.inst 3 (by decide)
  have y : Seq ctx (iff (edge Q 64 3) (Half.value 4 3)) := b.second.second.inst 3 (by decide)
  have l : Seq ctx (imp (le 63 14) (imp (le 64 14)
      (imp (edge Q 63 3) (imp (edge Q 64 3) (eq 63 64))))) :=
    s.spec.spec.inst 3 (by decide)
  have t := (l.mp a.second.first).mp b.second.first
  apply Seq.obtainEx (n.first.mp a.first) _ (fresh (by decide)) (by decide)
  exact (t.weak.mp Seq.top).mp (y.second.weak.mp (x.first.weak.mp Seq.top))

def functional : Tree (imp Orbit.indices (imp labels unique)) := by
  have z : Seq [labels,Orbit.indices] unique := by
    apply Seq.gen 4 _ (fresh (by decide))
    apply Seq.gen 63 _ (fresh (by decide))
    apply Seq.gen 64 _ (fresh (by decide))
    exact single.intro.intro
  exact z.intro.intro.proof

def pair := conj First.ticket (conj Half.output (conj Double.equations
  (conj labels (conj unique (ex 64 Image.laws)))))
def statement := ex 14 (ex 1 (ex 65 pair))

private def join : Tree (imp Reduction.data (imp First.ticket (ex 65 pair))) := by
  let Γ := [First.ticket,Reduction.data]
  have t : Seq Γ First.ticket := Seq.top
  have d : Seq Γ Reduction.data := Seq.top.weak
  have a := ((Seq.mp.liftTree Half.derive).mp d).mp t
  have b := ((Seq.mp.liftTree Double.derive).mp d).mp t
  have l := ((Seq.mp.liftTree indices).mp d).mp t.first
  have u := ((Seq.mp.liftTree functional).mp d.second.second.second.first.second.first).mp l
  have v := (Seq.mp.liftTree Image.derive).mp d
  have z : Seq Γ (ex 65 pair) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    have c : Seq (Half.output::Γ) Half.output := Seq.top
    exact Seq.witness 65 (Seq.pair t.weak (Seq.pair c (Seq.pair (b.weak.mp c)
      (Seq.pair l.weak (Seq.pair u.weak (v.weak.mp c.first))))))
  exact z.intro.intro.proof

def derive : Tree (imp Reduction.data statement) := by
  have d : Seq [Reduction.data] Reduction.data := Seq.top
  have a := (Seq.mp.liftTree First.derive).mp d
  have b := (Seq.mp.liftTree join).mp d
  have z : Seq [Reduction.data] statement := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.top : Seq [ex 1 First.ticket,Reduction.data] (ex 1 First.ticket))
      _ (fresh (by decide)) (by decide)
    exact Seq.witness 14 (Seq.witness 1 (b.weak.weak.mp Seq.top))
  exact z.intro.proof

def facts := conj Bundle.facts (conj RightOrbit.endpoint statement)
def output := Stage.bind facts 58

def ofEnriched : Tree (imp Direct.enriched output) := by
  let p := conj Reduction.data (conj Squares.formula NoCycles.two)
  have d : Seq [p] p := Seq.top
  have z : Seq [p] facts :=
    Seq.pair ((Seq.mp.liftTree Bundle.openTree).mp d.first)
      (Seq.pair ((Seq.mp.liftTree RightOrbit.last).mp d.first)
        ((Seq.mp.liftTree derive).mp d.first))
  exact Stage.liftBind z.intro.proof 58

def tape : Checked (imp Direct.enriched output) := compile ofEnriched

theorem verified :
    B.Prf .zf (code ofEnriched) (toB (imp Direct.enriched output)).code = true :=
  checked ofEnriched

#check tape
#print axioms verified

end LTF.C.Hilbert.Readout.Split
