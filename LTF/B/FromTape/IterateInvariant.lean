import LTF.B.FromTape.IterateSeed

/-! Range preservation for one more recursion level. Only the
preservation law of its child operation is needed here. Neither
the induction nor the projections inspect its particular syntax. -/
namespace LTF.B.FromTape.Iterate.Invariant
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow)
open Body.Witness.Index (sound)
open Range (good)
open Seed (law)

def init (p : Formula) := conj (vacuous 3) (ex 21 (conj p (query 3 21)))
def first (i : Nat) := conj (nat i) (query 3 i)
def start := init (nat 21)
def propagation := law (imp (nat 31) (imp (nat 10) (nat 11)))

private def zeroEqual : Tree (imp (vacuous 3) (imp (vacuous 4) (eq 3 4))) :=
  specialize 8 3 emptyUnique (by decide)

private def unique : Tree (imp (point 4)
    (imp (query 4 21) (imp (query 4 18) (eq 21 18)))) := by
  let Δ := [query 4 18,query 4 21,point 4]
  let b := conj (entryAt 11 4 10) (all 11 (imp (query 4 11) (eq 10 11)))
  have h : Seq Δ (ex 10 b) := Seq.top.weak.weak
  have u : Seq Δ (query 4 21) := Seq.top.weak
  have v : Seq Δ (query 4 18) := Seq.top
  have c : Seq (b::Δ) b := Seq.top
  have e : Seq (b::Δ) (eq 10 21) := (c.second.inst 21 (by decide)).mp u.weak
  have d : Seq (b::Δ) (eq 10 18) := (c.second.inst 18 (by decide)).mp v.weak
  have r : Seq (b::Δ) (eq 21 18) := eqMove e d rfl
  exact (Seq.obtainEx h r (fresh (by decide)) (by decide)).intro.intro.intro.proof

def base : Tree (imp (conj values start) (Induction.base (good 0))) := by
  let Δ := [query 4 18,interval 4,vacuous 4,conj values start]
  have v : Seq Δ (query 4 18) := Seq.top
  have m : Seq Δ (interval 4) := Seq.top.weak
  have z : Seq Δ (vacuous 4) := Seq.top.weak.weak
  have h : Seq Δ (conj values start) := Seq.top.weak.weak.weak
  have p : Seq Δ (point 4) := (h.first.inst 4 (by decide)).mp m
  have e := ((Seq.mp.liftTree zeroEqual).mp h.second.first).mp z
  have a : Seq (first 21::Δ) (first 21) := Seq.top
  have q : Seq (first 21::Δ) (query 4 21) := eqMove e.weak a.second (by decide)
  have n : Seq (first 21::Δ) (nat 21) := a.first
  have d := (((Seq.mp.liftTree unique).mp p.weak).mp q).mp v.weak
  have k : Seq (first 21::Δ) (nat 18) := eqMove (x := 21) (y := 18) (p := nat 21) d n (by decide)
  have r := Seq.obtainEx h.second.second k (fresh (by decide)) (by decide)
  have w := Seq.gen 18 r.intro (fresh (by decide))
  exact (Seq.gen 4 w.intro.intro (fresh (by decide))).intro.proof

def controls := conj (nat 20) (conj (Formula.succAt 20 1)
  (conj values (conj (nat 31) (propagation.change 0 20))))

private def fromPoint : Tree (imp (entryAt 11 4 10) (query 4 10)) := sound rfl

def step : Tree (imp controls (Induction.onNaturals (good 0))) := by
  let Δ := [query 5 18,interval 5,Formula.succAt 4 5,good 4,nat 4,controls]
  have v : Seq Δ (query 5 18) := Seq.top
  have m : Seq Δ (interval 5) := Seq.top.weak
  have s : Seq Δ (Formula.succAt 4 5) := Seq.top.weak.weak
  have ih : Seq Δ (good 4) := Seq.top.weak.weak.weak
  have h : Seq Δ controls := Seq.top.weak.weak.weak.weak.weak
  have e := ((((Seq.mp.liftTree previousIndex).mp h.first).mp h.second.first).mp s).mp m
  let b := conj (entryAt 11 4 10) (all 11 (imp (query 4 11) (eq 10 11)))
  have p : Seq Δ (ex 10 b) := (h.second.second.first.inst 4 (by decide)).mp e.second
  have a : Seq (b::Δ) b := Seq.top
  have q := (Seq.mp.liftTree fromPoint).mp a.first
  have n : Seq (b::Δ) (nat 10) := ((ih.mp e.second).inst 10 (by decide)).weak.mp q
  have r := (h.second.second.second.second.inst 4 (by decide)).mp e.first
  have t := ((r.inst 5 (by decide)).mp s).spec.weak.mp q
  have u : Seq (b::Δ) (imp (nat 31) (imp (nat 10) (nat 18))) :=
    (t.inst 18 (by decide)).mp v.weak
  have k := (u.mp h.second.second.second.first.weak).mp n
  have w := Seq.obtainEx p k (fresh (by decide)) (by decide)
  have o := Seq.gen 18 w.intro (fresh (by decide))
  have g := Seq.gen 5 o.intro.intro (fresh (by decide))
  exact (Seq.gen 4 g.intro.intro (fresh (by decide))).intro.proof

private def earlier : Tree (imp (nat 20) (imp (Formula.succAt 20 1)
    (all 9 (imp (interval 9) (nat 9))))) :=
  specialize 0 20 intervalNatural (by decide)

private def atEndpoint : Tree (imp controls (imp start (all 9 (good 9)))) := by
  let Δ := [start,controls]
  have a : Seq Δ start := Seq.top
  have h : Seq Δ controls := Seq.top.weak
  have z := (Seq.mp.liftTree base).mp (h.second.second.first.pair a)
  have s := (Seq.mp.liftTree step).mp h
  have clear : Induction.Clear (good 0) :=
    ⟨by decide,by decide,by decide,by decide⟩
  have d := ((Seq.mp.liftTree (Induction.guardedProof _ clear)).mp z).mp s
  have n := ((Seq.mp.liftTree earlier).mp h.first).mp h.second.first
  have m : Seq (interval 9::Δ) (interval 9) := Seq.top
  have u : Seq (interval 9::Δ) (good 9) :=
    (d.inst 9 (by decide)).weak.mp (n.spec.weak.mp m)
  exact (Seq.gen 9 (u.mp m).intro (fresh (by decide))).intro.intro.proof

def allValues : Arrow frame (imp start (imp (nat 31) (imp propagation (all 9 (good 9))))) := by
  let Δ := [propagation,nat 31,start,frame]
  have s : Seq Δ propagation := Seq.top
  have x : Seq Δ (nat 31) := Seq.top.weak
  have z : Seq Δ start := Seq.top.weak.weak
  have h : Seq Δ frame := Seq.top.weak.weak.weak
  have t := specialize 20 0 atEndpoint (by decide)
  have d := h.first.pair (h.second.first.pair (h.second.second.pair (x.pair s)))
  exact (((Seq.mp.liftTree t).mp d).mp z).intro.intro.intro.intro.proof

def operands := conj (nat 10) (nat 31)
def atEach : Arrow frame (imp (all 9 (good 9)) (imp (nat 31) (law operands))) := by
  let Δ := [query 9 11,query 8 10,Formula.succAt 8 9,mem 8 0,nat 31,all 9 (good 9),frame]
  have a : Seq Δ (query 8 10) := Seq.top.weak
  have j : Seq Δ (Formula.succAt 8 9) := Seq.top.weak.weak
  have m : Seq Δ (mem 8 0) := Seq.top.weak.weak.weak
  have x : Seq Δ (nat 31) := Seq.top.weak.weak.weak.weak
  have g : Seq Δ (all 9 (good 9)) := Seq.top.weak.weak.weak.weak.weak
  have f : Seq Δ frame := Seq.top.weak.weak.weak.weak.weak.weak
  have e := ((((Seq.mp.liftTree indices).mp f.first).mp f.second.first).mp m).mp j
  have u : Seq Δ (Range.outputs 8) := (g.inst 8 (by decide)).mp e.first
  have b : Seq Δ (nat 10) := (u.inst 10 (by decide)).mp a
  have p := Seq.gen 11 (b.pair x).intro (fresh (by decide))
  have q := Seq.gen 10 p.intro (fresh (by decide))
  have r := Seq.gen 9 q.intro (fresh (by decide))
  exact (Seq.gen 8 r.intro (fresh (by decide))).intro.intro.intro.proof

def atEnd : Arrow frame (imp (all 9 (good 9)) (imp Assemble.finalValue (nat 32))) := by
  let Δ := [Assemble.finalValue,all 9 (good 9),frame]
  have y : Seq Δ Assemble.finalValue := Seq.top
  have u : Seq Δ (all 9 (good 9)) := Seq.top.weak
  have f : Seq Δ frame := Seq.top.weak.weak
  have t : Seq Δ (iff (interval 0) (leq 0 0)) := f.second.first.inst 0 (by decide)
  have m := t.second.mp (Seq.intro (Seq.ax (.refl 0)))
  have v : Seq Δ (Range.outputs 0) := (u.inst 0 (by decide)).mp m
  exact ((v.inst 32 (by decide)).mp y).intro.intro.intro.proof

#print axioms allValues
#print axioms atEach
#print axioms atEnd

end LTF.B.FromTape.Iterate.Invariant
