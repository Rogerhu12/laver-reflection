import LTF.UG3.Labels
import LTF.UG3.TableTest

/-! The two ordered pairs of a binary constructor are formed inside
the given limit stage. The label is recognized internally, including
when reporting an arbitrary solution to the constructor predicate. -/
namespace LTF.UG3.Labels
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open SyntaxTags (label)
open Ordered (op)
open Inward (sameIn RankInputs twoPoints coordinateTest)
open Natural (hypotheses)
open TruthBound (stage)
open CodeClosure (fresh natAt)
open Relativize (rel Same)
set_option maxRecDepth 8192

def test (i : Nat) (p : Formula) :=
  conj (imp p (mem i 200)) (imp (mem i 200) (sameIn 200 p))
def constructorTest (p : Formula) := test 52 p
def binary (k : Nat) := all 50 (all 51 (imp (conj (mem 50 200) (mem 51 200))
  (all 52 (constructorTest (Three.tag k 52 50 51)))))
def unary := all 51 (imp (mem 51 200) (all 52 (constructorTest Three.notCode)))

def pairs (v : Nat) := all 60 (all 61 (imp (conj (mem 60 v) (mem 61 v))
  (all 62 (imp (op 62 60 61) (mem 62 v)))))

def stagePairs : Rule stage (pairs 200) := by
  have p : Seq [Square.rankData] (pairs Height.D) :=
    Alpha.convert ((Seq.mp.liftTree Square.orderedAt).mp Seq.top) (by decide)
  have u : Seq [] (imp stage (pairs 200)) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize Height.D p.intro.proof))).inst 201
      (by decide)).inst 200 (by decide)
  exact u.proof

def pairTests (i j k : Nat) := imp (twoPoints 200 i j) (test k (op k i j))
def pairRule (u : RankInputs) : Rule stage (imp hypotheses
    (all 60 (all 61 (all 62 (pairTests 60 61 62))))) := by
  let Γ := [twoPoints 200 60 61,hypotheses,stage]
  have h : Seq Γ hypotheses := Seq.top.weak
  have m : Seq Γ (twoPoints 200 60 61) := Seq.top
  have x : Seq Γ (pairs 200) := (Seq.mp.liftTree stagePairs).mp Seq.top.weak.weak
  have y := (Seq.mp.liftTree u.pairs200).mp h.first.first
  have z : Seq Γ (imp (mem 62 200) (coordinateTest 200 (op 62 60 61) 60 61)) :=
    ((y.inst 62 (by decide)).inst 60 (by decide)).inst 61 (by decide)
  have v : Seq Γ (test 62 (op 62 60 61)) := Seq.pair (x.spec.spec.mp m).spec
    (Seq.intro (TableTest.readable (z.weak.mp Seq.top) m.weak))
  exact (Seq.gen 60 (Seq.gen 61 (Seq.gen 62 v.intro (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))).intro.intro.proof

private def join {Γ : List Formula} {i : Nat} {a p : Formula}
    (h : Seq Γ (test i a)) (d : Seq Γ (imp (mem i 200) (constructorTest p)))
    (fr : Fresh i Γ) (e : (mem 52 200).occurs i = false) :
    Seq Γ (constructorTest (ex i (conj a p))) := by
  have f : Seq Γ (imp (ex i (conj a p)) (mem 52 200)) := by
    let Δ := [conj a p,ex i (conj a p)] ++ Γ
    have y : Seq Δ (conj a p) := Seq.top
    have z := (d.weak.weak.mp (h.first.weak.weak.mp y.first)).first.mp y.second
    exact Seq.intro (Seq.obtainEx Seq.top z (fr.cons (by simp [ex,occurs])) e)
  have t : Same (mem i 200::mem 52 200::Γ) 200 a := h.second.weak.weak.mp Seq.top
  have b : Same (mem i 200::mem 52 200::Γ) 200 p :=
    (d.weak.weak.mp Seq.top).second.mp Seq.top.weak
  have k : Seq (mem 52 200::Γ) (imp (conj a p) (mem i 200)) := by
    have r : Seq (conj a p::mem 52 200::Γ) (conj a p) := Seq.top
    exact Seq.intro (h.first.weak.weak.mp r.first)
  exact Seq.pair f (Seq.intro (Relativize.underEx t b.weak k (fr.cons e)))

private def readLabel (k : Nat) (a : Rule hypotheses (law k)) (b : Rule (label k) (natAt 15)) :
    Rule hypotheses (test 15 (label k)) := by
  have h : Seq [hypotheses] hypotheses := Seq.top
  have t : Seq [hypotheses] (imp (natAt 15) (mem 15 200)) := h.second.inst 15 (by decide)
  exact (Seq.pair (Seq.intro (t.weak.mp ((Seq.mp.liftTree b).mp Seq.top)))
    ((Seq.mp.liftTree a).mp h)).intro.proof

private def tagTest (u : RankInputs) (k : Nat)
    (a : Rule hypotheses (law k)) (b : Rule (label k) (natAt 15)) :
    Rule stage (imp hypotheses (binary k)) := by
  let Γ := [twoPoints 200 50 51,hypotheses,stage]
  have h : Seq Γ hypotheses := Seq.top.weak
  have t := ((Seq.mp.liftTree (pairRule u)).mp (Seq.top.weak.weak : Seq Γ stage)).mp h
  have x : Seq Γ (pairTests 50 51 14) :=
    ((t.inst 50 (by decide)).inst 51 (by decide)).inst 14 (by decide)
  have y : Seq Γ (pairTests 15 14 52) :=
    ((t.inst 15 (by decide)).inst 14 (by decide)).inst 52 (by decide)
  have c : Seq (mem 14 200::Γ) (imp (mem 15 200) (constructorTest (op 52 15 14))) :=
    Seq.intro (y.weak.weak.mp (Seq.pair Seq.top Seq.top.weak))
  have q := join ((Seq.mp.liftTree (readLabel k a b)).mp h.weak)
    c (fresh (by decide)) (by decide)
  have r : Seq Γ (constructorTest (Three.tag k 52 50 51)) :=
    join (x.mp Seq.top) q.intro (fresh (by decide)) (by decide)
  exact (Seq.gen 50 (Seq.gen 51 (Seq.gen 52 r (fresh (by decide))).intro
    (fresh (by decide))) (fresh (by decide))).intro.intro.proof

def negation (u : RankInputs) : Rule stage (imp hypotheses unary) := by
  let Γ := [mem 51 200,hypotheses,stage]
  have h : Seq Γ hypotheses := Seq.top.weak
  have t := ((Seq.mp.liftTree (pairRule u)).mp (Seq.top.weak.weak : Seq Γ stage)).mp h
  have x : Seq Γ (pairTests 15 51 52) :=
    ((t.inst 15 (by decide)).inst 51 (by decide)).inst 52 (by decide)
  have d : Seq Γ (imp (mem 15 200) (constructorTest (op 52 15 51))) :=
    Seq.intro (x.weak.mp (Seq.pair Seq.top Seq.top.weak))
  have r := join ((Seq.mp.liftTree (readLabel 2 two CodeClosure.n2)).mp h)
    d (fresh (by decide)) (by decide)
  exact (Seq.gen 51 (Seq.gen 52 r (fresh (by decide))).intro
    (fresh (by decide))).intro.intro.proof

def equality (u : RankInputs) := tagTest u 0 zero CodeClosure.n0
def membership (u : RankInputs) := tagTest u 1 one CodeClosure.n1
def arrow (u : RankInputs) := tagTest u 3 three CodeClosure.n3
def binder (u : RankInputs) := tagTest u 4 four CodeClosure.n4

end LTF.UG3.Labels
