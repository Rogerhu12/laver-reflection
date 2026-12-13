import LTF.UG3.Square
import LTF.C.AtomicClause

/-! Uniform set bounds for assignments and satisfaction relations.
Each pair envelope costs two power bounds. A third bound contains
every subset of that envelope, with no choice of a particular graph. -/
namespace LTF.UG3.TruthBound
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (sub)
open Ordered (op)
open EntryCanon (query)
open PairEnvelope (cover)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def stage := ((conj OpenB.low OpenB.domainStage).change 1 201).change 3 200
def closure := conj (RankCover.result.change 31 200) (RankPower.result.change 31 200)

private def facts : Rule stage closure := by
  let ready := (RankCover.input.change 30 201).change 31 200
  have t : Seq [stage] (imp stage (ex 20 ready)) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 Square.rankWitness))).inst 201
      (by decide)).inst 200 (by decide)
  have c : Seq [stage] (imp ready (RankCover.result.change 31 200)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankCover.derive))).inst 201
      (by decide)).inst 200 (by decide)
  have r : Seq [stage] (imp ((RankPair.input.change 30 201).change 31 200)
      (RankPower.result.change 31 200)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPower.derive))).inst 201
      (by decide)).inst 200 (by decide)
  have d : Seq [stage] closure := by
    apply Seq.obtainEx (t.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.pair (c.weak.mp Seq.top) (r.weak.mp Seq.top.first)
  exact d.intro.proof

def cell (z a b : Nat) := conj (mem 37 a) (conj (mem 38 b) (op z 37 38))
def pairs (g a b : Nat) := all 34 (imp (mem 34 g) (ex 37 (ex 38 (cell 34 a b))))
def sized (a b e : Nat) := all 36 (imp (pairs 36 a b) (mem 36 e))
def inputs (a b : Nat) := conj (mem a 200) (mem b 200)
def family (a b : Nat) := ex 63 (conj (mem 63 200) (sized a b 63))

private def wide := conj (mem 60 200) (conj (sub 51 60) (sub 54 60))
private def grows (a b : Nat) := conj (mem b 200) (cover a b)
private def data := conj wide (conj (grows 60 61) (conj (grows 61 62) (grows 62 63)))

private def one : Rule data (imp (cell 34 51 54) (mem 34 62)) := by
  let Γ := [cell 34 51 54,data]
  have h : Seq Γ data := Seq.top.weak
  have x : Seq Γ (cell 34 51 54) := Seq.top
  have a : Seq Γ (imp (mem 37 51) (mem 37 60)) := h.first.second.first.inst 37 (by decide)
  have b : Seq Γ (imp (mem 38 54) (mem 38 60)) := h.first.second.second.inst 38 (by decide)
  have d := Seq.pair h.second.first.second h.second.second.first.second
  have l := Seq.pair (a.mp x.first) (b.mp x.second.first)
  exact ((((Seq.mp.liftTree PairEnvelope.boundPair).mp d).mp l).mp x.second.second).intro.intro.proof

private def allSets : Rule data (sized 51 54 63) := by
  let Γ := [pairs 36 51 54,data]
  have h : Seq Γ data := Seq.top.weak
  have g : Seq Γ (pairs 36 51 54) := Seq.top
  have a : Seq Γ (imp (sub 36 62) (mem 36 63)) := h.second.second.second.second.inst 36 (by decide)
  have v : Seq (mem 34 36::Γ) (mem 34 62) := by
    apply Seq.obtainEx (g.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact ((Seq.mp.liftTree one).mp h.weak.weak.weak).mp Seq.top
  have s : Seq Γ (sub 36 62) := Alpha.convert (Seq.gen 34 v.intro (fresh (by decide))) (by decide)
  exact (Seq.gen 36 (a.mp s).intro (fresh (by decide))).intro.proof

def envelope : Rule closure (imp (inputs 51 54) (family 51 54)) := by
  let Γ := [inputs 51 54,closure]
  have h : Seq Γ closure := Seq.top.weak
  have p : Seq Γ (all 60 (imp (mem 60 200) (ex 61 (grows 60 61)))) := h.second
  have q : Seq Γ (all 60 (imp (mem 60 200) (ex 62 (grows 60 62)))) :=
    Alpha.convert p (by decide)
  have r : Seq Γ (all 60 (imp (mem 60 200) (ex 63 (grows 60 63)))) :=
    Alpha.convert p (by decide)
  have a : Seq Γ (imp (mem 61 200) (ex 62 (grows 61 62))) := q.inst 61 (by decide)
  have b : Seq Γ (imp (mem 62 200) (ex 63 (grows 62 63))) := r.inst 62 (by decide)
  have d : Seq Γ (family 51 54) := by
    apply Seq.obtainEx (h.first.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (p.spec.weak.mp Seq.top.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (a.weak.weak.mp Seq.top.first) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (b.weak.weak.weak.mp Seq.top.first) _ (fresh (by decide)) (by decide)
    let Δ := grows 62 63::grows 61 62::grows 60 61::wide::Γ
    have v : Seq Δ data := Seq.pair Seq.top.weak.weak.weak
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))
    exact Seq.witness 63 (Seq.pair Seq.top.first ((Seq.mp.liftTree allSets).mp v))
  exact d.intro.intro.proof

private def trans : Rule stage (Endpoint.trans 200) := by
  have d : Seq [] (imp stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  exact d.proof

private def tupleShape : Rule (AtomicClause.maps 49 6 3) (pairs 49 6 3) := by
  let p := AtomicClause.maps 49 6 3
  let Γ := [mem 34 49,p]
  have h : Seq Γ p := Seq.top.weak
  have b : Seq Γ (imp (mem 34 49) (ex 37 (ex 38 (conj (mem 37 6) (op 34 37 38))))) :=
    h.first.first.inst 34 (by decide)
  have r : Seq Γ (all 37 (all 38 (imp (query 49 37 38) (mem 38 3)))) :=
    Alpha.convert h.second (by decide)
  have g : Seq Γ (imp (query 49 37 38) (mem 38 3)) := r.spec.spec
  have d : Seq Γ (ex 37 (ex 38 (cell 34 6 3))) := by
    apply Seq.obtainEx (b.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let w := conj (mem 37 6) (op 34 37 38)
    let Δ := w::ex 38 w::Γ
    have u : Seq Δ w := Seq.top
    have z : Seq Δ (mem 34 49) := Seq.top.weak.weak
    have e : Seq Δ (query 49 37 38) := by
      let n := all 16 (neg (conj (mem 16 49) (op 16 37 38)))
      have k : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair z u.second).weak (k.inst 34 (by decide))
    exact Seq.witness 37 (Seq.witness 38
      (Seq.pair u.first (Seq.pair (g.weak.weak.mp e) u.second)))
  exact (Seq.gen 34 d.intro (fresh (by decide))).intro.proof

def assignments (v : Nat) := all 49 (imp (AtomicClause.maps 49 6 v) (mem 49 63))
def assigned (v : Nat) := conj (mem 63 200) (assignments v)

private def collect : Rule (conj (mem 63 200) (sized 6 3 63)) (assigned 3) := by
  let p := conj (mem 63 200) (sized 6 3 63)
  have h : Seq [p] p := Seq.top
  have f : Seq [p] (imp (pairs 49 6 3) (mem 49 63)) := h.second.inst 49 (by decide)
  have u : Seq [AtomicClause.maps 49 6 3,p] (pairs 49 6 3) :=
    (Seq.mp.liftTree tupleShape).mp Seq.top
  exact (Seq.pair h.first (Seq.gen 49 (f.weak.mp u).intro (fresh (by decide)))).intro.proof

/-- One and the same set in the rank contains all assignments. -/
def tuples : Rule closure (imp (inputs 6 3) (ex 63 (assigned 3))) := by
  let Γ := [inputs 6 3,closure]
  have h : Seq Γ (imp closure (imp (inputs 6 3) (family 6 3))) :=
    ((Seq.mp.liftTree (.generalize 51 (.generalize 54 envelope))).inst 6
      (by decide)).inst 3 (by decide)
  have k := (h.mp (Seq.top.weak : Seq Γ closure)).mp (Seq.top : Seq Γ (inputs 6 3))
  exact ((Seq.mp.liftTree (Stage.liftEx 63 collect)).mp k).intro.intro.proof

private def mapInside (v : Nat) := all 10 (imp (AtomicClause.maps 10 6 v) (mem 10 200))

private def enter : Rule (Endpoint.trans 200) (imp (assigned 3) (mapInside 3)) := by
  let Γ := [assigned 3,Endpoint.trans 200]
  have h : Seq Γ (assigned 3) := Seq.top
  have u : Seq Γ (Endpoint.trans 200) := Seq.top.weak
  have t : Seq Γ (imp (mem 63 200) (all 41 (imp (mem 41 63) (mem 41 200)))) :=
    u.inst 63 (by decide)
  have r : Seq Γ (imp (mem 10 63) (mem 10 200)) := (t.mp h.first).inst 10 (by decide)
  have k : Seq Γ (imp (AtomicClause.maps 10 6 3) (mem 10 63)) :=
    h.second.inst 10 (by decide)
  have a := Seq.intro (r.weak.mp (k.weak.mp Seq.top))
  exact (Seq.gen 10 a (fresh (by decide))).intro.intro.proof

def maps : Rule stage (imp (conj (mem 6 200) (mem 3 200))
    (all 10 (imp (AtomicClause.maps 10 6 3) (mem 10 200)))) := by
  let Γ := [inputs 6 3,stage]
  have h : Seq Γ stage := Seq.top.weak
  have k := (Seq.mp.liftTree enter).mp ((Seq.mp.liftTree trans).mp h)
  have a := (Seq.mp.liftTree tuples).mp ((Seq.mp.liftTree facts).mp h)
  have d : Seq Γ (mapInside 3) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact k.weak.mp Seq.top
  exact d.intro.intro.proof

def typed (v s : Nat) := all 34 (imp (mem 34 s) (ex 37 (ex 49
  (conj (mem 37 7) (conj (AtomicClause.maps 49 6 v) (op 34 37 49))))))
def relations (v : Nat) := all 47 (imp (typed v 47) (mem 47 64))
def collected (v : Nat) := conj (mem 64 200) (relations v)
def objects (v : Nat) := conj (mem 6 200) (conj (mem v 200) (mem 7 200))

private def rows : Rule (assignments 3) (imp (typed 3 47) (pairs 47 7 63)) := by
  let Γ := [mem 34 47,typed 3 47,assignments 3]
  have h : Seq Γ (typed 3 47) := Seq.top.weak
  have a : Seq Γ (assignments 3) := Seq.top.weak.weak
  have d : Seq Γ (ex 37 (ex 49 (conj (mem 37 7) (conj (mem 49 63) (op 34 37 49))))) := by
    apply Seq.obtainEx (h.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let p := conj (mem 37 7) (conj (AtomicClause.maps 49 6 3) (op 34 37 49))
    have w : Seq (p::ex 49 p::Γ) p := Seq.top
    have i := a.spec.weak.weak.mp w.second.first
    exact Seq.witness 37 (Seq.witness 49 (Seq.pair w.first (Seq.pair i w.second.second)))
  have k : Seq Γ (ex 37 (ex 38 (cell 34 7 63))) := Alpha.convert d (by decide)
  exact (Seq.gen 34 k.intro (fresh (by decide))).intro.intro.intro.proof

private def relationsBound : Rule (assignments 3) (imp (sized 7 63 64) (relations 3)) := by
  let Γ := [typed 3 47,sized 7 63 64,assignments 3]
  have v : Seq Γ (sized 7 63 64) := Seq.top.weak
  have d : Seq Γ (imp (pairs 47 7 63) (mem 47 64)) := v.inst 47 (by decide)
  have f : Seq Γ (pairs 47 7 63) :=
    ((Seq.mp.liftTree rows).mp Seq.top.weak.weak).mp Seq.top
  exact (Seq.gen 47 (d.mp f).intro (fresh (by decide))).intro.intro.proof

private def familyTwo := ex 64 (conj (mem 64 200) (sized 51 54 64))
private def shift : Rule closure (imp (inputs 51 54) familyTwo) :=
  cut envelope (underImp (inputs 51 54) (Alpha.sound 64 (family 51 54) familyTwo (by decide)))

private def liftFamily : Rule closure (imp (inputs 7 63)
    (ex 64 (conj (mem 64 200) (sized 7 63 64)))) := by
  have d : Seq [] (all 51 (all 54 (imp closure (imp (inputs 51 54) familyTwo)))) :=
    ⟨.generalize 51 (.generalize 54 shift)⟩
  exact ((d.inst 7 (by decide)).inst 63 (by decide)).proof

/-- A single upper bound for all relations satisfying the shape clause.
No recursive truth hypothesis is required for this estimate. -/
def tables : Rule closure (imp (objects 3) (ex 64 (collected 3))) := by
  let Γ := [objects 3,closure]
  have h : Seq Γ closure := Seq.top.weak
  have a : Seq Γ (objects 3) := Seq.top
  have p := ((Seq.mp.liftTree tuples).mp h).mp (Seq.pair a.first a.second.first)
  have k := (Seq.mp.liftTree liftFamily).mp h
  have d : Seq Γ (ex 64 (collected 3)) := by
    apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
    have g : Seq (assigned 3::Γ) (assigned 3) := Seq.top
    have z := k.weak.mp (Seq.pair a.second.second.weak g.first)
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    let t := conj (mem 64 200) (sized 7 63 64)
    have u : Seq (t::assigned 3::Γ) t := Seq.top
    have e := ((Seq.mp.liftTree relationsBound).mp g.second.weak).mp u.second
    exact Seq.witness 64 (Seq.pair u.first e)
  exact d.intro.intro.proof

private def lower : Rule (Endpoint.trans 200) (imp (collected 3)
    (all 47 (imp (typed 3 47) (mem 47 200)))) := by
  let Γ := [collected 3,Endpoint.trans 200]
  have h : Seq Γ (Endpoint.trans 200) := Seq.top.weak
  have u : Seq Γ (collected 3) := Seq.top
  have a : Seq Γ (imp (mem 64 200) (all 41 (imp (mem 41 64) (mem 41 200)))) :=
    h.inst 64 (by decide)
  have k : Seq Γ (imp (mem 47 64) (mem 47 200)) := (a.mp u.first).inst 47 (by decide)
  have r := Seq.intro (k.weak.mp (u.second.spec.weak.mp Seq.top))
  exact (Seq.gen 47 r (fresh (by decide))).intro.intro.proof

def allTables : Rule stage (imp (objects 3) (all 47 (imp (typed 3 47) (mem 47 200)))) := by
  let Γ := [objects 3,stage]
  have h : Seq Γ stage := Seq.top.weak
  have k := (Seq.mp.liftTree lower).mp ((Seq.mp.liftTree trans).mp h)
  have e := (Seq.mp.liftTree tables).mp ((Seq.mp.liftTree facts).mp h)
  have d : Seq Γ (all 47 (imp (typed 3 47) (mem 47 200))) := by
    apply Seq.obtainEx (e.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact k.weak.mp Seq.top
  exact d.intro.intro.proof

private def alpha {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 64 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 64 p q e)).mp h

private def src : Rule AtomicClause.sat₀ (typed 3 8) := by
  have h : Seq [AtomicClause.sat₀] AtomicClause.sat₀ := Seq.top
  have d : Seq [AtomicClause.sat₀] (typed 3 8) := alpha h.first (by decide +kernel)
  exact d.intro.proof

private def dst : Rule AtomicClause.sat₁ (typed 4 9) := by
  have h : Seq [AtomicClause.sat₁] AtomicClause.sat₁ := Seq.top
  have d : Seq [AtomicClause.sat₁] (typed 4 9) := alpha h.first (by decide +kernel)
  exact d.intro.proof

def sat : Rule stage (imp (objects 3) (imp AtomicClause.sat₀ (mem 8 200))) := by
  let Γ := [AtomicClause.sat₀,objects 3,stage]
  have h : Seq Γ stage := Seq.top.weak.weak
  have i : Seq Γ (objects 3) := Seq.top.weak
  have k : Seq Γ (imp (typed 3 8) (mem 8 200)) :=
    (((Seq.mp.liftTree allTables).mp h).mp i).inst 8 (by decide)
  exact (k.mp ((Seq.mp.liftTree src).mp Seq.top)).intro.intro.intro.proof

def sat' : Rule stage (imp (objects 4) (imp AtomicClause.sat₁ (mem 9 200))) := by
  let Γ := [AtomicClause.sat₁,objects 4,stage]
  have a : Seq Γ (imp stage (imp (objects 4) (all 47 (imp (typed 4 47) (mem 47 200))))) :=
    (Seq.mp.liftTree (.generalize 3 allTables)).inst 4 (by decide)
  have k : Seq Γ (imp (typed 4 9) (mem 9 200)) :=
    ((a.mp Seq.top.weak.weak).mp Seq.top.weak).inst 9 (by decide)
  exact (k.mp ((Seq.mp.liftTree dst).mp Seq.top)).intro.intro.intro.proof

end LTF.UG3.TruthBound
