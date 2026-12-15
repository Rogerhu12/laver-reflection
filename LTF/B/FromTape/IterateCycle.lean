import LTF.B.FromTape.IterateInvariant
import LTF.B.FromTape.IterateReverse

/-! One induction step on the nesting of arithmetic recursions.
The successor relation in the outer recursion is arbitrary. The
two proofs about it are used pointwise, with naturalness of its
arguments obtained by the separate range induction. -/
namespace LTF.B.FromTape.Iterate.Cycle
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Body.Witness (Arrow both same underEx moveIn moveOut functionAt)
open Seed (law compose)
open Assemble (pairs total finalValue)
open Invariant (operands)

def vars := conj (nat 31) (nat 0)
def initial (b : Formula) := ex 21 (conj b (query 3 21))
def beginAt (b : Formula) := conj (vacuous 3) (initial b)
def startAt (b : Formula) := ex 3 (ex 21 (conj (vacuous 3) (conj (query 3 21) b)))

def payload (a p : Formula) := conj (Formula.succAt 0 1) (conj (fromB (functionAt 4 2 1))
  (conj (vacuous 3) (conj (initial a) (conj finalValue (samples p)))))

def original (a p : Formula) := ex 1 (ex 2 (ex 3 (payload a p)))
def graph (b q : Formula) :=
  conj pairs (conj total (conj (startAt b) (conj (law q) finalValue)))
def implementation (b q : Formula) := conj (nat 31) (conj (nat 0) (ex 2 (graph b q)))

structure SeedData (a b : Formula) where
  first : Arrow a b
  back : Arrow b a
  natural : Arrow a (nat 21)

structure Operation (p q : Formula) where
  ready : Ready p
  align : Arrow (Seed.packed (target p)) (samples p)
  forward : Arrow operands (imp (target p) q)
  natural : Arrow operands (imp (target p) (nat 11))
  reverse : Arrow q (target p)

variable {a b p q : Formula}

private def exchange (u : Arrow a b) (c : Formula) : Arrow (conj a c) (conj c b) := by
  have h : Seq [conj a c] (conj a c) := Seq.top
  exact (h.second.pair ((Seq.mp.liftTree u).mp h.first)).intro.proof

private def start (u : Arrow a b) : Arrow (beginAt a) (startAt b) := by
  have w := moveIn 21 (vacuous 3) (conj a (query 3 21)) (by decide)
  have v := underEx 21 (both (same (vacuous 3)) (exchange u (query 3 21)))
  have h : Seq [beginAt a] (beginAt a) := Seq.top
  exact (Seq.witness 3 ((Seq.mp.liftTree (compose w v)).mp h)).intro.proof

private def backStart (u : Arrow b a) : Arrow (startAt b) (ex 3 (beginAt a)) := by
  let c := query 3 21
  have h : Seq [conj c b] (conj c b) := Seq.top
  have r : Arrow (conj c b) (conj a c) :=
    (((Seq.mp.liftTree u).mp h.second).pair h.first).intro.proof
  have v := underEx 21 (both (same (vacuous 3)) r)
  exact underEx 3 (compose v (moveOut 21 (vacuous 3) (conj a c) (by decide)))

private def grow (op : Operation p q) : Arrow (law (target p)) Invariant.propagation := by
  let Δ := [nat 10,nat 31,target p]
  have x : Seq Δ (nat 10) := Seq.top
  have y : Seq Δ (nat 31) := Seq.top.weak
  have z : Seq Δ (target p) := Seq.top.weak.weak
  have r := ((Seq.mp.liftTree op.natural).mp (x.pair y)).mp z
  exact Seed.mapLaw r.intro.intro.intro.proof

private def applyOp (op : Operation p q) :
    Arrow (conj (law operands) (law (target p))) (law q) := by
  have h : Seq [conj operands (target p)] (conj operands (target p)) := Seq.top
  exact Seed.mergeLaw (((Seq.mp.liftTree op.forward).mp h.first).mp h.second).intro.proof

private def recover (op : Operation p q) : Arrow (conj frame (law q)) (samples p) :=
  compose (both (same frame) (Seed.mapLaw op.reverse))
    (compose (Seed.existsSteps (target p)) (compose (Seed.pack (target p)) op.align))

def build (z : SeedData a b) (op : Operation p q) :
    Arrow (conj vars (payload a p)) (conj (implementation b q) (nat 32)) := by
  let Δ := [conj vars (payload a p)]
  have h : Seq Δ (conj vars (payload a p)) := Seq.top
  have x := h.first.first
  have y := h.first.second
  have d := h.second.first
  have g := h.second.second.first
  have v := h.second.second.second
  have first : Seq Δ (beginAt a) := v.first.pair v.second.first
  have o := v.second.second.first
  have u := v.second.second.second
  have f : Seq Δ frame := y.pair (d.pair ((Seq.mp.liftTree Plus.getFunction).mp g))
  have old := (Seq.mp.liftTree Plus.getPairs).mp g
  have k : Seq Δ (law (target p)) := ((Seq.mp.liftTree (convertSteps op.ready)).mp f).mp u
  have m := (Seq.mp.liftTree (grow op)).mp k
  have j : Arrow (beginAt a) Invariant.start :=
    both (same (vacuous 3)) (underEx 21 (both z.natural (same (query 3 21))))
  have r := (Seq.mp.liftTree j).mp first
  have n := ((((Seq.mp.liftTree Invariant.allValues).mp f).mp r).mp x).mp m
  have t := (((Seq.mp.liftTree Invariant.atEach).mp f).mp n).mp x
  have l := (Seq.mp.liftTree (applyOp op)).mp (t.pair k)
  have i := (Seq.mp.liftTree (start z.first)).mp first
  have c := (Seq.mp.liftTree Assemble.totalSingle).mp f
  have e := (((Seq.mp.liftTree Assemble.strengthen).mp d).mp n).mp old
  have w : Seq Δ (graph b q) := e.pair (c.pair (i.pair (l.pair o)))
  have output := (((Seq.mp.liftTree Invariant.atEnd).mp f).mp n).mp o
  exact ((x.pair (y.pair (Seq.witness 2 w))).pair output).intro.proof

structure Names (b q : Formula) : Prop where
  first : (graph b q).occurs 1 = false
  third : (graph b q).occurs 3 = false

private def forget {u v : Formula} (i : Nat) (f : vars.occurs i = false)
    (h : v.occurs i = false) (r : Arrow (conj vars u) v) : Arrow (conj vars (ex i u)) v := by
  have t : Seq [conj vars (ex i u)] (conj vars (ex i u)) := Seq.top
  have d := (Seq.mp.liftTree r).mp (t.first.weak.pair Seq.top)
  exact (Seq.obtainEx t.second d (by simp [Fresh,conj,ex,occurs,f]) h).intro.proof

def forward (z : SeedData a b) (op : Operation p q) (n : Names b q) :
    Arrow vars (imp (original a p) (conj (implementation b q) (nat 32))) := by
  have h₃ : (conj (implementation b q) (nat 32)).occurs 3 = false := by
    simp [implementation,conj,ex,occurs,n.third,
      show (nat 31).occurs 3 = false by decide,show (nat 0).occurs 3 = false by decide,
      show (nat 32).occurs 3 = false by decide]
  have h₂ : (conj (implementation b q) (nat 32)).occurs 2 = false := by
    simp [implementation,conj,ex,occurs,
      show (nat 31).occurs 2 = false by decide,show (nat 0).occurs 2 = false by decide,
      show (nat 32).occurs 2 = false by decide]
  have h₁ : (conj (implementation b q) (nat 32)).occurs 1 = false := by
    simp [implementation,conj,ex,occurs,n.first,
      show (nat 31).occurs 1 = false by decide,show (nat 0).occurs 1 = false by decide,
      show (nat 32).occurs 1 = false by decide]
  have u := forget 3 (by decide) h₃ (build z op)
  have v := forget 2 (by decide) h₂ u
  have w := forget 1 (by decide) h₁ v
  have h : Seq [original a p,vars] (original a p) := Seq.top
  exact ((Seq.mp.liftTree w).mp (Seq.top.weak.pair h)).intro.intro.proof

private def rewind (z : SeedData a b) (op : Operation p q) (n : Names b q) :
    Arrow (nat 0) (imp (Formula.succAt 0 1) (imp (graph b q) (original a p))) := by
  let Δ := [graph b q,Formula.succAt 0 1,nat 0]
  have g : Seq Δ (graph b q) := Seq.top
  have d : Seq Δ (Formula.succAt 0 1) := Seq.top.weak
  have y : Seq Δ (nat 0) := Seq.top.weak.weak
  have e := ((Seq.mp.liftTree Reverse.recoverPairs).mp d).mp g.first
  have v := ((Seq.mp.liftTree Reverse.recoverValues).mp d).mp g.second.first
  have f : Seq Δ frame := y.pair (d.pair v)
  have t := (Seq.mp.liftTree Reverse.recoverFunction).mp (e.pair v)
  have h := (Seq.mp.liftTree (backStart z.back)).mp g.second.second.first
  have l := (Seq.mp.liftTree (recover op)).mp (f.pair g.second.second.second.first)
  have u := g.second.second.second.second
  have c : Seq (beginAt a::Δ) (beginAt a) := Seq.top
  have w : Seq (beginAt a::Δ) (payload a p) :=
    d.weak.pair (t.weak.pair (c.first.pair (c.second.pair (u.weak.pair l.weak))))
  have s := Seq.witness 1 (Seq.witness 2 (Seq.witness 3 w))
  have k : Fresh 3 Δ :=
    (fresh (i := 3) (Δ := [Formula.succAt 0 1,nat 0]) (by decide)).cons n.third
  exact (Seq.obtainEx h s k (by simp [ex,occurs])).intro.intro.intro.proof

def reverse (z : SeedData a b) (op : Operation p q) (n : Names b q) :
    Arrow (implementation b q) (original a p) := by
  let Δ := [implementation b q]
  have g : Seq Δ (implementation b q) := Seq.top
  have d := (Seq.mp.liftTree Generate.successorDomain).mp g.second.first
  have h := (Seq.mp.liftTree (rewind z op n)).mp g.second.first
  have w : Seq (Formula.succAt 0 1::graph b q::Δ) (original a p) :=
    (h.weak.weak.mp Seq.top).mp Seq.top.weak
  have u : Fresh 1 (graph b q::Δ) := by
    simp [Fresh,Δ,implementation,conj,ex,occurs,n.first,
      show (nat 31).occurs 1 = false by decide,show (nat 0).occurs 1 = false by decide]
  have k : Fresh 2 Δ := by
    simp [Fresh,Δ,implementation,conj,ex,occurs,
      show (nat 31).occurs 2 = false by decide,show (nat 0).occurs 2 = false by decide]
  have s := Seq.obtainEx d.weak w u (by simp [original,ex,occurs])
  exact (Seq.obtainEx g.second.second s k (by simp [original,ex,occurs])).intro.proof

#print axioms forward
#print axioms reverse

end LTF.B.FromTape.Iterate.Cycle
