import LTF.UG2.AbsoluteLimit
import LTF.UG2.RankRules
import LTF.C.Induction
import LTF.C.OrdinalIndex

/-! G14. Adapted from UG3/Inductive and UG3/OmegaTests. Guarded
induction suffices in one direction. For the reverse direction, test
the very set omega given by the above-omega clause. -/
namespace LTF.UG2.Absolute.Natural
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered)
open Relativize (rel)
open Induction (natBase natStep)
open Relation (fresh)
open Height (D)
set_option maxRecDepth 16384
set_option maxHeartbeats 12500000

def natAt (n : Nat) := Statement.inductiveAtZero.change 0 n
def closed (r : Nat) := all 0 (imp Statement.inductiveAtZero (mem 0 r))
def base := Induction.base (mem 0 3)
def step := Induction.step (mem 0 3)
def zero := all 7 (neg (mem 7 4))
def hypotheses := conj (region) (closed 250)

def successor : Rule region (imp (here 4) (imp (here 5) (reads (succAt 4 5)))) := by
  have h : Seq [here 5,here 4,region] region := Seq.top.weak.weak
  exact (((Seq.mp.liftTree Absolute.successor).mp h).mp
    (Seq.pair Seq.top.weak Seq.top)).intro.intro.intro.proof

def recoverZero : Rule hypotheses (imp (rel 250 base) base) := by
  let Γ := [zero,rel 250 base,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak
  have k : Seq Γ (rel 250 base) := Seq.top.weak
  have n : Seq Γ (natAt 4) := (Seq.mp.liftTree natBase).spec.mp Seq.top
  have t : Seq Γ (imp (natAt 4) (mem 4 250)) := h.second.inst 4 (by decide)
  have d := t.mp n
  have w := (((Seq.mp.liftTree vacuum).mp h.first).mp d).first.mp Seq.top
  exact (Seq.gen 4 ((k.spec.mp d).mp w).intro (fresh (by decide))).intro.intro.proof

def recoverStep : Rule hypotheses (imp (rel 250 step) (Induction.onNaturals (mem 0 3))) := by
  let Γ := [succAt 4 5,mem 4 3,natAt 4,rel 250 step,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (rel 250 step) := Seq.top.weak.weak.weak
  have n : Seq Γ (natAt 4) := Seq.top.weak.weak
  have b : Seq Γ (natAt 5) := ((Seq.mp.liftTree natStep).spec.mp n).spec.mp Seq.top
  have t : Seq Γ (imp (natAt 4) (mem 4 250)) := h.second.inst 4 (by decide)
  have k : Seq Γ (imp (natAt 5) (mem 5 250)) := h.second.inst 5 (by decide)
  have a := t.mp n
  have d := k.mp b
  have w := ((((Seq.mp.liftTree successor).mp h.first).mp a).mp d).first.mp Seq.top
  have y := (((m.spec.mp a).mp Seq.top.weak).spec.mp d).mp w
  have z := Seq.gen 5 y.intro (fresh (by decide))
  exact (Seq.gen 4 z.intro.intro (fresh (by decide))).intro.intro.proof

def restrict : Rule hypotheses (imp (natAt 6) (rel 250 (natAt 6))) := by
  let Γ := [rel 250 step,rel 250 base,mem 3 250,natAt 6,hypotheses]
  have h : Seq Γ hypotheses := Seq.top.weak.weak.weak.weak
  have b := ((Seq.mp.liftTree recoverZero).mp h).mp Seq.top.weak
  have s := ((Seq.mp.liftTree recoverStep).mp h).mp Seq.top
  have k := ((Seq.mp.liftTree (Induction.guardedProof (mem 0 3)
    (by constructor <;> decide))).mp b).mp s
  have d : Seq Γ (imp (natAt 6) (mem 6 3)) := k.inst 6 (by decide)
  exact (Seq.gen 3 (d.mp Seq.top.weak.weak.weak).intro.intro.intro
    (fresh (by decide))).intro.intro.proof

def omega := all 0 (iff (mem 0 3) Statement.inductiveAtZero)
def includes (r : Nat) := ex 3 (conj (mem 3 r) omega)
def evidence := conj (mem 3 250) omega
def data := conj (region) evidence

private def initial : Rule data (rel 250 base) := by
  let Γ := [rel 250 zero,mem 4 250,data]
  have d : Seq Γ data := Seq.top.weak.weak
  have p := (((Seq.mp.liftTree vacuum).mp d.first).mp Seq.top.weak).second.mp Seq.top
  have a : Seq Γ (iff (mem 4 3) (natAt 4)) := d.second.second.inst 4 (by decide)
  have m := a.second.mp ((Seq.mp.liftTree natBase).spec.mp p)
  exact (Seq.gen 4 m.intro.intro (fresh (by decide))).intro.proof

private def advance : Rule data (rel 250 step) := by
  let Γ := [rel 250 (succAt 4 5),mem 5 250,mem 4 3,mem 4 250,data]
  have d : Seq Γ data := Seq.top.weak.weak.weak.weak
  have x : Seq Γ (iff (mem 4 3) (natAt 4)) := d.second.second.inst 4 (by decide)
  have y : Seq Γ (iff (mem 5 3) (natAt 5)) := d.second.second.inst 5 (by decide)
  have r := (((Seq.mp.liftTree successor).mp d.first).mp Seq.top.weak.weak.weak).mp Seq.top.weak
  have z := ((Seq.mp.liftTree natStep).spec.mp (x.first.mp Seq.top.weak.weak)).spec.mp
    (r.second.mp Seq.top)
  have u := Seq.gen 5 (y.second.mp z).intro.intro (fresh (by decide))
  exact (Seq.gen 4 u.intro.intro (fresh (by decide))).intro.proof

private def back : Rule data (imp (rel 250 (natAt 6)) (natAt 6)) := by
  let Γ := [rel 250 (natAt 6),data]
  have t : Seq Γ (rel 250 (natAt 6)) := Seq.top
  have d : Seq Γ data := Seq.top.weak
  have n : Seq Γ (iff (mem 6 3) (natAt 6)) := d.second.second.inst 6 (by decide)
  have a := (t.spec.mp d.second.first).mp ((Seq.mp.liftTree initial).mp d)
  exact (n.first.mp (a.mp ((Seq.mp.liftTree advance).mp d))).intro.intro.proof

private def bounded : Rule data (closed 250) := by
  let Γ := [Statement.inductiveAtZero,data]
  have h : Seq Γ data := Seq.top.weak
  have u := (((Seq.mp.liftTree ((down.inst 3 (by decide)).inst 0 (by decide)).proof).mp h.first).mp h.second.first)
  have d := u.mp (h.second.second.spec.second.mp Seq.top)
  exact (Seq.gen 0 d.intro (fresh (by decide))).intro.proof

def tests (r : Nat) := conj (closed r)
  (all 6 (iff (natAt 6) (rel r (natAt 6))))

def derive : Rule (region) (imp (includes 250) (tests 250)) := by
  have h : Seq [evidence,region] data := Seq.pair Seq.top.weak Seq.top
  have d := (Seq.mp.liftTree bounded).mp h
  have u := (Seq.mp.liftTree restrict).mp (Seq.pair h.first d)
  have v := (Seq.mp.liftTree back).mp h
  have w := Seq.pair d (Seq.gen 6 (Seq.pair u v) (fresh (by decide)))
  exact (Height.unpack [3] w (by decide)).intro.intro.proof

private def indices : Rule layered (all 34 (imp (mem 34 27) (mem 34 D))) := by
  have z : Seq [layered] (ex RankRule.H Square.readyRank) := ⟨Square.ranksAt⟩
  have v : Seq [Square.readyRank,layered] (all 34 (imp (mem 34 27) (mem 34 D))) := by
    have h : Seq [Square.readyRank,layered] Square.readyRank := Seq.top
    have d : Seq [Square.readyRank,layered] (imp ((OrdinalIndex.input.change 30 27).change 31 D)
        (all 34 (imp (mem 34 27) (mem 34 D)))) :=
      ((Seq.mp.liftTree (.generalize 30 (.generalize 31 OrdinalIndex.derive))).inst 27
        (by decide)).inst D (by decide)
    exact d.mp (Seq.pair h.second (Seq.pair h.first.second.second.first
      (Seq.pair h.first.first h.first.second.first)))
  exact (Seq.obtainEx z v (fresh (by decide +kernel)) (by decide)).intro.proof

def inDomain : Rule layered (includes D) := by
  have h : Seq [layered] layered := Seq.top
  have a : Seq [layered] (includes 27) :=
    (Seq.mp.liftTree (Alpha.sound 96 (OpenB.read (B.EmbeddingFormula.aboveOmega
      (27 : Fin 100))) (includes 27) (by decide +kernel))).mp h.second.first.second.first
  have t : Seq [layered] (imp (mem 3 27) (mem 3 D)) :=
    ((Seq.mp.liftTree indices).mp h).inst 3 (by decide)
  have b : Seq [conj (mem 3 27) omega,layered] (includes D) :=
    Seq.witness 3 (Seq.pair (t.weak.mp Seq.top.first) Seq.top.second)
  exact (Seq.obtainEx a b (fresh (by decide +kernel)) (by decide)).intro.proof

private def domainClosed : Rule (conj (Stable.closed D) (includes D)) (closed D) := by
  let c := conj (Stable.closed D) (includes D)
  let p := conj (mem 3 D) omega
  let Γ := [Statement.inductiveAtZero,p,c]
  have h : Seq Γ c := Seq.top.weak.weak
  have t : Seq Γ p := Seq.top.weak
  have a := ((h.first.first.inst 3 (by decide)).mp t.first).inst 0 (by decide)
  have z := Seq.gen 0 (a.mp (t.second.spec.second.mp Seq.top)).intro (fresh (by decide))
  exact (Seq.obtainEx (Seq.top (Γ := []) (p := c)).second z (fresh (by decide))
    (by decide)).intro.proof

def source : Rule layered (closed D) := by
  have h : Seq [layered] layered := Seq.top
  exact ((Seq.mp.liftTree domainClosed).mp (Seq.pair ((Seq.mp.liftTree Stable.domain).mp h)
    ((Seq.mp.liftTree inDomain).mp h))).intro.proof

def includesRank : Rule region (imp (here D) (imp (includes D) (includes 250))) := by
  let p := conj (mem 3 D) omega
  let Γ := [p,includes D,here D,region]
  have h : Seq Γ region := Seq.top.weak.weak.weak
  have d : Seq Γ p := Seq.top
  have a := ((((Seq.mp.liftTree ((down.inst D (by decide)).inst 3 (by decide)).proof).mp h).mp Seq.top.weak.weak).mp d.first)
  have w := Seq.witness 3 (Seq.pair a d.second)
  exact (Seq.obtainEx Seq.top w (fresh (by decide)) (by decide)).intro.intro.intro.proof

end LTF.UG2.Absolute.Natural
