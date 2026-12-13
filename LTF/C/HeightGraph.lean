import LTF.C.HeightBox
import LTF.C.RowSeparation

/-! The measured relation is a set of ordered pairs. On a nonidentity
trace it records precisely the values on gamma of representatives.
The identity is assigned every available height, so an identity graph
on D need not have gamma in its domain. -/
namespace LTF.C.Hilbert.HeightGraph
open Formula
open Stage (elt covered)
open Descent (I H A edge)
open Height (K F D T gamma pool clean describes tests cell inSquare)
open RowSeparation (realized measure exactGraph)
open TraceCarrier (law)

private theorem fr {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def graph := exactGraph .heightData H
def bounded := all K (imp (mem K pool)
  (all 2 (imp (edge K gamma 2) (mem 2 A))))
def reaches := all F (imp (mem F pool)
  (imp (neg (describes D I F)) (ex 2 (edge F gamma 2))))
def poolFacts := conj (mem gamma A) (conj bounded reaches)
def inputs := conj law (conj (elt I) poolFacts)
def output := conj graph (conj Height.record covered)
def result := ex H output

private def box := all 47 (all 48 (imp (conj (elt 47) (mem 48 A))
  (EntryCanon.query 61 47 48)))

private def admitPairs : Tree (imp box (RowSeparation.admits .heightData)) := by
  have a : Seq [box] box := Seq.top
  have u : Seq [box] (imp (conj (elt 45) (mem 46 A)) (EntryCanon.query 61 45 46)) :=
    (a.inst 45 (by decide)).inst 46 (by decide)
  have d : Seq [box] (imp (measure 45 46) (EntryCanon.query 61 45 46)) :=
    Seq.intro (u.weak.mp Seq.top.first)
  exact (Seq.gen 45 (Seq.gen 46 d (fr (by decide))) (fr (by decide))).intro.proof

def separate : Tree (ex H graph) := by
  have d : Seq [] (ex H graph) := by
    apply Seq.obtainEx (Seq.mp.liftTree HeightBox.derive) _ (fr (by decide)) (by decide +kernel)
    have h : Seq [box] box := Seq.top
    have s := (Seq.mp.liftTree (RowSeparation.relation .heightData)).mp
      ((Seq.mp.liftTree admitPairs).mp h)
    apply Seq.obtainEx s _ (fr (by decide)) (by decide +kernel)
    let p := conj (RowSeparation.contained .heightData) (exactGraph .heightData 60)
    have w : Seq [p,box] p := Seq.top
    have n : Seq [all H (neg graph),p,box] (all H (neg graph)) := Seq.top
    exact Seq.deny w.second.weak (n.inst 60 (by decide +kernel))
  exact d.proof

def record : Tree (imp graph (imp law (imp bounded Height.record))) := by
  let Γ := [bounded,law,graph]
  have b : Seq Γ bounded := Seq.top
  have h : Seq Γ law := Seq.top.weak
  have g : Seq Γ graph := Seq.top.weak.weak
  have q : Seq Γ (iff (edge H T 2) (measure T 2)) :=
    (g.inst T (by decide +kernel)).inst 2 (by decide +kernel)
  let x := conj (mem K pool) (edge K gamma 2)
  let y := conj (clean T) (describes D T K)
  have a : Seq (y::x::Γ) x := Seq.top.weak
  have d : Seq (y::x::Γ) y := Seq.top
  have m := (b.spec.weak.weak.mp a.first).spec.mp a.second
  have t := (((Seq.mp.liftTree TraceCarrier.outputMember).mp h.weak.weak).mp a.first).mp d
  have r : Seq (y::x::Γ) (realized T 2) :=
    Seq.witness K (Seq.pair a.first (Seq.pair d.second a.second))
  have e := q.second.weak.weak.mp (Seq.pair (Seq.pair t m) (Seq.intro r.weak))
  have z := Seq.gen T e.intro.intro (fr (by decide +kernel))
  have u := Seq.gen 2 z (fr (by decide +kernel))
  exact (Seq.gen K u (fr (by decide +kernel))).intro.intro.intro.proof

def extract : Tree (imp graph (imp Height.source (conj (elt 3) (realized 3 1)))) := by
  have g : Seq [Height.source,graph] graph := Seq.top.weak
  have s : Seq [Height.source,graph] Height.source := Seq.top
  have u : Seq [Height.source,graph] (iff (edge H 3 1) (measure 3 1)) :=
    (g.inst 3 (by decide +kernel)).inst 1 (by decide +kernel)
  have t := u.first.mp s.second.second
  exact (Seq.pair t.first.first (t.second.mp s.second.first)).intro.intro.proof

private def equal : Tree (imp (clean 41) (imp (clean I)
    (imp (describes D 41 F) (imp (describes D I F) (eq 41 I))))) := by
  let Γ := [describes D I F,describes D 41 F,clean I,clean 41]
  have a : Seq Γ (describes D 41 F) := Seq.top.weak
  have b : Seq Γ (describes D I F) := Seq.top
  have w : Seq Γ (tests D (iff (cell 41) (cell I))) := by
    apply Seq.gen 15 _ (fr (by decide))
    apply Seq.gen 16 _ (fr (by decide))
    apply Seq.intro
    have s := a.weak.spec.spec.mp Seq.top
    have t := b.weak.spec.spec.mp Seq.top
    exact Seq.pair (Seq.intro (t.second.weak.mp (s.first.weak.mp Seq.top)))
      (Seq.intro (s.second.weak.mp (t.first.weak.mp Seq.top)))
  let d := Tree.generalize 47 (Tree.generalize 48 PairExt.compare)
  have u : Seq Γ (imp (clean 41) (imp (clean I)
      (imp (tests D (iff (cell 41) (cell I))) (eq 41 I)))) :=
    ((Seq.mp.liftTree d).inst 41 (by decide)).inst I (by decide)
  exact (((u.mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak).mp w).intro.intro.intro.intro.proof

private def value := ex 0 (conj (mem 0 A) (edge H 41 0))
private def getValue : Tree (imp graph (imp (measure 41 2) value)) := by
  let Γ := [measure 41 2,graph]
  have m : Seq Γ (measure 41 2) := Seq.top
  have g : Seq Γ graph := Seq.top.weak
  have r : Seq Γ (iff (edge H 41 2) (measure 41 2)) :=
    (g.inst 41 (by decide +kernel)).inst 2 (by decide +kernel)
  have n : Seq (all 0 (neg (conj (mem 0 A) (edge H 41 0)))::Γ)
      (all 0 (neg (conj (mem 0 A) (edge H 41 0)))) := Seq.top
  have v : Seq Γ value := Seq.deny (Seq.pair m.first.second (r.second.mp m)).weak
    (n.inst 2 (by decide))
  exact v.intro.intro.proof

private def ctx := [elt 41,inputs,graph]
private def atIdentity : Seq ctx (imp (eq 41 I) value) := by
  have p : Seq ctx inputs := Seq.top.weak
  have g : Seq ctx graph := Seq.top.weak.weak
  have q : Seq ctx (imp graph (imp (measure 41 gamma) value)) :=
    (Seq.mp.liftTree (Tree.generalize 2 getValue)).inst gamma (by decide +kernel)
  have m : Seq (eq 41 I::ctx) (measure 41 gamma) :=
    Seq.pair (Seq.pair Seq.top.weak p.second.second.first.weak)
      (Seq.intro (Seq.boom Seq.top.weak Seq.top))
  exact ((q.mp g).weak.mp m).intro

private def outside : Seq ctx (imp (neg (eq 41 I)) value) := by
  have p : Seq ctx inputs := Seq.top.weak
  have g : Seq ctx graph := Seq.top.weak.weak
  have a : Seq ctx (TraceCarrier.eligible 41) :=
    (p.first.inst 41 (by decide +kernel)).first.mp Seq.top
  have i : Seq ctx (clean I) :=
    ((p.first.inst I (by decide +kernel)).first.mp p.second.first).first
  have b : Seq ctx (imp (mem F pool) (all 2 (imp (edge F gamma 2) (mem 2 A)))) :=
    p.second.second.second.first.inst F (by decide)
  have u := ((Seq.mp.liftTree equal).mp a.first).mp i
  apply Seq.intro
  apply Seq.obtainEx a.second.weak _ (fr (by decide +kernel)) (by decide)
  let Δ := TraceCarrier.witness 41 F::neg (eq 41 I)::ctx
  have w : Seq Δ (TraceCarrier.witness 41 F) := Seq.top
  have n : Seq Δ (neg (describes D I F)) :=
    Seq.deny ((u.weak.weak.mp w.second).weak.mp Seq.top) Seq.top.weak.weak
  have v := (p.second.second.second.second.spec.weak.weak.mp w.first).mp n
  apply Seq.obtainEx v _ (fr (by decide +kernel)) (by decide)
  have h : Seq (edge F gamma 2::Δ) (realized 41 2) := by
    let r := conj (mem K pool) (conj (describes D 41 K) (edge K gamma 2))
    have j : Seq (all K (neg r)::edge F gamma 2::Δ) (all K (neg r)) := Seq.top
    exact Seq.deny (Seq.pair w.first.weak (Seq.pair w.second.weak Seq.top)).weak
      (j.inst F (by decide +kernel))
  have m := (b.weak.weak.mp w.first).spec.weak.mp Seq.top
  exact ((Seq.mp.liftTree getValue).mp g.weak.weak.weak).mp
    (Seq.pair (Seq.pair Seq.top.weak.weak.weak m) (Seq.intro h.weak))

def cover : Tree (imp graph (imp inputs covered)) := by
  have n : Seq (neg value::ctx) (neg (eq 41 I)) :=
    Seq.deny (atIdentity.weak.weak.mp Seq.top) Seq.top.weak
  have v : Seq ctx value := Seq.raa (outside.weak.mp n) Seq.top
  exact (Seq.gen 41 v.intro (fr (by decide +kernel))).intro.intro.proof

def derive : Tree (imp inputs result) := by
  have a : Seq [inputs] inputs := Seq.top
  have d : Seq [inputs] result := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fr (by decide +kernel)) (by decide +kernel)
    have g : Seq [graph,inputs] graph := Seq.top
    have r := (((Seq.mp.liftTree record).mp g).mp a.first.weak).mp a.second.second.second.first.weak
    have c := ((Seq.mp.liftTree cover).mp g).mp a.weak
    exact Seq.witness H (Seq.pair g (Seq.pair r c))
  exact d.intro.proof

def tape : Checked (imp inputs result) := compile derive
#check tape
#print axioms tape
#check extract
#print axioms extract
end LTF.C.Hilbert.HeightGraph
