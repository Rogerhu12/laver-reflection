import LTF.UG3.MemberBridge
import LTF.C.Witness

/-! Keep both the atomic clauses and the update comparison for the
very same internal language, assignment length and truth graphs. -/
namespace LTF.UG3.Empty
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open AtomicClause
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def convert {Γ : List Formula} {p q : Formula} (h : Seq Γ p)
    (e : Alpha.check 60 p q = true) : Seq Γ q :=
  (Seq.mp.liftTree (Alpha.sound 60 p q e)).mp h

def view := conj generated (conj (clause 3 8) (conj (clause 4 9) WitnessTransfer.matchesAt))

private def src : Rule sat₀ (clause 3 8) := by
  let Γ := [maps 10 6 3,sat₀]
  have h : Seq Γ sat₀ := Seq.top.weak
  have m : Seq Γ (maps 10 6 3) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 3)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (rule 10 8) := convert t.second.first (by decide +kernel)
  exact (Seq.gen 10 d.intro (fresh (by decide +kernel))).intro.proof

private def dst : Rule sat₁ (clause 4 9) := by
  let Γ := [maps 10 6 4,sat₁]
  have h : Seq Γ sat₁ := Seq.top.weak
  have m : Seq Γ (maps 10 6 4) := Seq.top
  have a : Seq Γ (OpenB.read (B.EmbeddingFormula.mapsTo (10 : Fin 11) 6 4)) :=
    convert m (by decide +kernel)
  have t := h.second.spec.mp a
  have d : Seq Γ (rule 10 9) := convert t.second.first (by decide +kernel)
  exact (Seq.gen 10 d.intro (fresh (by decide +kernel))).intro.proof

def inspect : Rule WitnessTransfer.matrix view := by
  have h : Seq [WitnessTransfer.matrix] WitnessTransfer.matrix := Seq.top
  have g : Seq [WitnessTransfer.matrix] generated := convert h.first.first.first.first (by decide +kernel)
  have s := (Seq.mp.liftTree src).mp h.first.second.first
  have t := (Seq.mp.liftTree dst).mp h.first.second.second.first
  exact (Seq.pair g (Seq.pair s (Seq.pair t h.second))).intro.proof

def off (s : Nat) := all 36 (all 37 (imp (conj (neg (eq 36 20)) (query s 36 37))
  (query 40 36 37)))
def body (s v r : Nat) := conj (conj (maps 40 6 v) (off s)) (query r 22 40)
def witness (s v r : Nat) := ex 40 (body s v r)
def tag := conj MemberTest.two secondTag

private def offAt : Rule MemberTest.two (imp (maps 11 6 4)
    (imp (query 11 21 41) (imp (query 40 21 41) (off 11)))) := by
  let test := conj (neg (eq 36 20)) (query 11 36 37)
  let Γ := [test,query 40 21 41,query 11 21 41,maps 11 6 4,MemberTest.two]
  have t : Seq Γ test := Seq.top
  have i : Seq Γ MemberTest.two := Seq.top.weak.weak.weak.weak
  have s : Seq Γ (maps 11 6 4) := Seq.top.weak.weak.weak
  have q : Seq Γ (query 11 21 41) := Seq.top.weak.weak
  have u : Seq Γ (query 40 21 41) := Seq.top.weak
  have d : Seq Γ (imp (maps 11 6 4) (imp (query 11 36 37) (mem 36 6))) :=
    (((((Seq.mp.liftTree (.generalize 30 (.generalize 33 (.generalize 34
      (.generalize 31 (.generalize 32 Tuple.domain)))))).inst 11 (by decide)).inst 6
      (by decide)).inst 4 (by decide)).inst 36 (by decide)).inst 37 (by decide)
  have b : Seq Γ (iff (mem 36 6) (imp (neg (eq 36 20)) (eq 36 21))) :=
    i.second.second.second.inst 36 (by decide)
  have e := (b.first.mp ((d.mp s).mp t.second)).mp t.first
  have a : Seq Γ (query 11 21 37) := eqMove e t.second (by decide)
  have v : Seq Γ (imp (Coordinate.total 11 6) (Coordinate.single 11 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 11 (by decide)).inst 6 (by decide)
  have k : Seq Γ (imp (mem 21 6) (Coordinate.singleAt 11 21)) :=
    (v.mp s.first.second).inst 21 (by decide)
  have l : Seq Γ (imp (query 11 21 41) (imp (query 11 21 37) (eq 41 37))) :=
    ((k.mp i.second.first).inst 41 (by decide)).inst 37 (by decide)
  have r : Seq Γ (query 40 21 37) := eqMove ((l.mp q).mp a) u (by decide)
  have x : Seq Γ (query 40 36 37) := by
    have n : Seq (neg (query 40 36 37)::Γ) (neg (query 40 21 37)) :=
      eqMove e.weak Seq.top (by decide)
    exact Seq.raa r.weak n
  have y := Seq.gen 36 (Seq.gen 37 x.intro (fresh (by decide))) (fresh (by decide))
  exact y.intro.intro.intro.intro.proof

def targetTuple := conj (maps 40 6 4) (Coordinate.name 40 42 41)
def positive : Rule tag (imp (clause 4 9) (imp (maps 11 6 4)
    (imp (query 11 21 41) (imp (mem 42 41) (imp targetTuple (witness 11 4 9)))))) := by
  let Γ := [targetTuple,mem 42 41,query 11 21 41,maps 11 6 4,clause 4 9,tag]
  have d : Seq Γ targetTuple := Seq.top
  have s : Seq Γ (maps 11 6 4) := Seq.top.weak.weak.weak
  have h : Seq Γ (clause 4 9) := Seq.top.weak.weak.weak.weak
  have t : Seq Γ tag := Seq.top.weak.weak.weak.weak.weak
  have i : Seq Γ Coordinate.index := Seq.pair t.first.first t.first.second.first
  have g : Seq Γ AtomicClause.guard := Seq.pair i.first (Seq.pair i.second t.second)
  have e : Seq Γ (imp (maps 40 6 4) (rule 40 9)) := h.inst 40 (by decide)
  have q := (e.mp d.first).spec.spec.spec.mp g
  have y : Seq Γ (imp Coordinate.index (imp (Coordinate.total 40 6)
      (imp (Coordinate.name 40 42 41) (iff (Coordinate.value 40) (mem 42 41))))) :=
    (((Seq.mp.liftTree Coordinate.read).inst 40 (by decide)).inst 42 (by decide)).inst 41 (by decide)
  have k := (((y.mp i).mp d.first.first.second).mp d.second).second.mp Seq.top.weak
  have a := ((((Seq.mp.liftTree offAt).mp t.first).mp s).mp Seq.top.weak.weak).mp d.second.second
  have r : Seq Γ (witness 11 4 9) :=
    Seq.witness 40 (Seq.pair (Seq.pair d.first a) (q.second.mp k))
  exact r.intro.intro.intro.intro.intro.intro.proof

private def reject : Rule (mem 21 6) (imp (Coordinate.total 55 6)
    (imp (query 55 21 31) (imp (vacuous 31) (neg (Coordinate.value 55))))) := by
  let Γ := [vacuous 31,query 55 21 31,Coordinate.total 55 6,mem 21 6]
  have m : Seq Γ (mem 21 6) := Seq.top.weak.weak.weak
  have v : Seq Γ (imp (Coordinate.total 55 6) (Coordinate.single 55 6)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 55 (by decide)).inst 6 (by decide)
  have u : Seq Γ (imp (mem 21 6) (Coordinate.singleAt 55 21)) :=
    (v.mp Seq.top.weak.weak).inst 21 (by decide)
  have e : Seq Γ (imp (query 55 21 46) (imp (query 55 21 31) (eq 46 31))) :=
    ((u.mp m).inst 46 (by decide)).inst 31 (by decide)
  have w : Seq Γ (neg (mem 45 31)) := (Seq.top : Seq Γ (vacuous 31)).inst 45 (by decide)
  have a : Seq (Coordinate.atValues 55 45 46::Γ) (Coordinate.atValues 55 45 46) := Seq.top
  have z : Seq (Coordinate.atValues 55 45 46::Γ) (mem 45 31) :=
    eqMove ((e.weak.mp a.second.first).mp Seq.top.weak.weak) a.second.second rfl
  have y : Seq Γ (all 45 (neg (ex 46 (Coordinate.atValues 55 45 46)))) :=
    Seq.gen 45 (Seq.deny (Seq.gen 46 (Seq.deny z w.weak) (fresh (by decide))).weak
      Seq.top) (fresh (by decide))
  have r : Seq Γ (neg (Coordinate.value 55)) := Seq.deny y.weak Seq.top
  exact r.intro.intro.intro.intro.proof

def negative : Rule tag (imp (clause 3 8) (imp (query 10 21 31)
    (imp (vacuous 31) (neg (witness 10 3 8))))) := by
  let b := body 10 3 8
  let Γ := [b,vacuous 31,query 10 21 31,clause 3 8,tag]
  have u : Seq Γ b := Seq.top
  have x : Seq Γ (vacuous 31) := Seq.top.weak
  have k : Seq Γ (query 10 21 31) := Seq.top.weak.weak
  have h : Seq Γ (clause 3 8) := Seq.top.weak.weak.weak
  have t : Seq Γ tag := Seq.top.weak.weak.weak.weak
  have n : Seq Γ (neg (eq 21 20)) := by
    have a : Seq (eq 21 20::Γ) (eq 21 20) := Seq.top
    have m : Seq (eq 21 20::Γ) (neg (eq 20 20)) := eqMove a t.first.second.second.first.weak rfl
    exact Seq.deny (Seq.ax (.refl 20)) m
  have q : Seq Γ (imp (conj (neg (eq 21 20)) (query 10 21 31)) (query 40 21 31)) :=
    (u.first.second.inst 21 (by decide)).inst 31 (by decide)
  have y := (q.mp (Seq.pair n k))
  have rj : Seq Γ (imp (mem 21 6) (imp (Coordinate.total 40 6)
      (imp (query 40 21 31) (imp (vacuous 31) (neg (Coordinate.value 40)))))) :=
    (Seq.mp.liftTree (.generalize 55 reject)).inst 40 (by decide)
  have z := (((rj.mp t.first.second.first).mp u.first.first.first.second).mp y).mp x
  have e : Seq Γ (imp (maps 40 6 3) (rule 40 8)) := h.inst 40 (by decide)
  have g : Seq Γ AtomicClause.guard := Seq.pair t.first.first (Seq.pair t.first.second.first t.second)
  have a := ((e.mp u.first.first).spec.spec.spec.mp g).first.mp u.second
  have d := Seq.gen 40 (Seq.deny a z) (fresh (by decide))
  have r : Seq [vacuous 31,query 10 21 31,clause 3 8,tag] (neg (witness 10 3 8)) :=
    Seq.deny d.weak Seq.top
  exact r.intro.intro.intro.intro.proof

end LTF.UG3.Empty
