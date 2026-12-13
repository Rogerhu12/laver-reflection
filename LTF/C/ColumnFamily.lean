import LTF.C.ProductAmbient
import LTF.C.SegmentWindow
import LTF.C.TraceUnit

/-! Realize the segment graphs and columns for every right trace
inside a single carrier. The same column witnesses recognition and
the conditional functionality assertion. -/
namespace LTF.C.Hilbert.ColumnFamily
open Formula
open Stage (carrier elt covered)
open Height (segments D gamma interpolation)
open Descent (I R)
open TraceProduct (ambient domainFacts)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def geometric := conj SegmentWindow.input ambient
def rows := conj (conj (elt I) (elt 49)) TraceUnit.identity
def valid := imp rows (conj TraceUnit.firstRow (imp interpolation (imp covered TraceUnit.total)))
def details := conj (SegmentGraph.law segments)
  (conj domainFacts (conj (TraceProduct.column R) (conj Height.recognize valid)))
def one := ex segments (ex R details)
def family := all 49 one
def result := ex carrier (conj TraceCarrier.law family)

private def seg := conj (SegmentGraph.law segments)
  (conj domainFacts (conj SegmentFill.filled SegmentCoherence.coherent))

private def enter : Seq [conj (TraceProduct.column R) Height.recognize,
    seg,TraceCarrier.law,geometric] details := by
  let Γ := [conj (TraceProduct.column R) Height.recognize,seg,TraceCarrier.law,geometric]
  have c : Seq Γ (conj (TraceProduct.column R) Height.recognize) := Seq.top
  have s : Seq Γ seg := Seq.top.weak
  have f : Seq Γ TraceNonunit.fields :=
    Seq.pair s.second.first (Seq.pair Seq.top.weak.weak c.first)
  have d : Seq Γ valid := by
    apply Seq.intro
    have w : Seq (rows::Γ) rows := Seq.top
    have u : Seq (rows::Γ) TraceUnit.unitInput :=
      Seq.pair w.first (Seq.pair w.second s.second.second.weak)
    exact Seq.pair (((Seq.mp.liftTree TraceUnit.unit).mp f.weak).mp u)
      (((Seq.mp.liftTree TraceUnit.derive).mp f.weak).mp u)
  exact Seq.pair s.first (Seq.pair s.second.first
    (Seq.pair c.first (Seq.pair c.second d)))

def realize : Tree (imp geometric (imp TraceCarrier.law one)) := by
  let Γ := [TraceCarrier.law,geometric]
  have h : Seq Γ geometric := Seq.top.weak
  have a : Seq Γ (ex segments seg) :=
    (Seq.mp.liftTree SegmentWindow.derive).mp h.first
  have t : Seq Γ one := by
    apply Seq.obtainEx a _ (fr (by decide +kernel)) (by decide +kernel)
    have s : Seq (seg::Γ) seg := Seq.top
    have b := ((Seq.mp.liftTree TraceProduct.makeColumn).mp s.second.first).mp
      h.second.weak
    apply Seq.obtainEx b _ (fr (by decide +kernel)) (by decide +kernel)
    exact Seq.witness segments (Seq.witness R enter)
  exact t.intro.intro.proof

def carrierExists : Tree (imp SegmentWindow.input (ex carrier TraceCarrier.law)) := by
  have h : Seq [SegmentWindow.input] SegmentWindow.input := Seq.top
  have a : Seq [SegmentWindow.input] (ex segments seg) :=
    (Seq.mp.liftTree SegmentWindow.derive).mp h
  have d : Seq [SegmentWindow.input] (ex carrier TraceCarrier.law) := by
    apply Seq.obtainEx a _ (fr (by decide +kernel)) (by decide +kernel)
    have s : Seq [seg,SegmentWindow.input] seg := Seq.top
    exact (Seq.mp.liftTree TraceCarrier.derive).mp s.second.first
  exact d.intro.proof

def derive : Tree (imp geometric result) := by
  have h : Seq [geometric] geometric := Seq.top
  have d : Seq [geometric] result := by
    apply Seq.obtainEx ((Seq.mp.liftTree carrierExists).mp h.first) _
      (fr (by decide +kernel)) (by decide +kernel)
    have v := ((Seq.mp.liftTree realize).mp h.weak).mp
      (Seq.top : Seq [TraceCarrier.law,geometric] TraceCarrier.law)
    exact Seq.witness carrier (Seq.pair Seq.top
      (Seq.gen 49 v (fr (by decide +kernel))))
  exact d.intro.proof

def tape : Checked (imp geometric result) := compile derive
#check tape
#print axioms tape
end LTF.C.Hilbert.ColumnFamily
