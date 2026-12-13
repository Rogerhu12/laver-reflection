import LTF.UG2.AbsScope
import LTF.UG2.Canonical

/-! Absoluteness of the limit test. All comparisons are on elements of
the ordinal being tested. Its nonemptiness uses the same downward closure
as the two levels of quantification in the transitivity clauses. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.UG2.Relation (fresh)
open Relativize (rel bounded boundedEx ident negative together every)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace LimitTest
private def lower := all 36 (imp (mem 36 64) (Endpoint.trans 36))
private def forward := imp (neg (mem 34 35)) (eq 34 35)
private def linear := all 34 (all 35 (imp (conj (mem 34 64) (mem 35 64))
  (imp (neg forward) (mem 35 34))))
private def last := all 34 (imp (mem 34 64) (ex 36 (conj (mem 36 64) (mem 34 36))))
def test := conj (conj (Endpoint.trans 64) (conj lower linear))
  (conj (neg (vacuous 64)) last)

def trans : Rule region (imp (here 64) (reads (Endpoint.trans 64))) := by
  let Γ := [here 64,region]
  have r : Seq Γ region := Seq.top.weak
  have a : Seq Γ (downAt 64 40) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 40 (by decide)
  have b : Seq Γ (downAt 40 41) :=
    ((Seq.mp.liftTree down.proof).inst 40 (by decide)).inst 41 (by decide)
  have x : Seq (mem 40 64::Γ) (here 40) := ((a.mp r).mp Seq.top).weak.mp Seq.top
  have y : Seq (mem 41 40::mem 40 64::Γ) (here 41) :=
    ((b.mp r).weak.mp x).weak.mp Seq.top
  have d : Seq Γ (reads (Endpoint.trans 64)) :=
    bounded 40 (fresh (by decide)) x (ident _)
      (bounded 41 (fresh (by decide)) y (ident _) (ident _))
  exact d.intro.intro.proof

private def ctx := [here 64,region]
private def r : Seq ctx region := Seq.top.weak

private def over34 : Seq ctx (imp (mem 34 64) (here 34)) := by
  have a : Seq ctx (downAt 64 34) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 34 (by decide)
  exact (a.mp r).mp Seq.top

private def over36 : Seq ctx (imp (mem 36 64) (here 36)) := by
  have a : Seq ctx (downAt 64 36) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 36 (by decide)
  exact (a.mp r).mp Seq.top

private def descend : Seq ctx (reads lower) := by
  have h : Seq ctx (imp (here 36) (reads (Endpoint.trans 36))) :=
    ((Seq.mp.liftTree (.generalize 64 trans)).inst 36 (by decide)).mp r
  have t := over36.weak.mp Seq.top
  exact bounded 36 (fresh (by decide)) t (ident _) (h.weak.mp t)

private def compare : Seq ctx (reads linear) := by
  have a : Seq ctx (downAt 64 35) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 35 (by decide)
  have b := (a.mp r).mp Seq.top
  have k : Seq (conj (mem 34 64) (mem 35 64)::ctx) (conj (mem 34 64) (mem 35 64)) := Seq.top
  exact twoAll 34 35 (fresh (by decide)) (fresh (by decide)) rfl
    (Seq.pair (over34.weak.mp k.first) (b.weak.mp k.second)) (ident _) (ident _)

def vacuum : Seq ctx (reads (vacuous 64)) := by
  have a : Seq ctx (downAt 64 7) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 7 (by decide)
  have b := (a.mp r).mp Seq.top
  have m : Seq ctx (iff (neg (mem 7 64)) (imp (here 7) (neg (mem 7 64)))) := by
    have u : Seq [mem 7 64,imp (here 7) (neg (mem 7 64)),here 64,region] (mem 7 64) :=
      Seq.top
    have f : Seq (imp (here 7) (neg (mem 7 64))::ctx) (imp (here 7) (neg (mem 7 64))) :=
      Seq.top
    exact Seq.pair (Seq.intro (Seq.intro Seq.top.weak))
      (Seq.intro (Seq.deny u (f.weak.mp (b.weak.weak.mp u))))
  exact every 7 (fresh (by decide)) m

private def notZero : Seq ctx (reads (neg (vacuous 64))) := negative vacuum

private def more : Seq ctx (reads last) := by
  exact bounded 34 (fresh (by decide)) (over34.weak.mp Seq.top) (ident _)
    (boundedEx 36 (fresh (by decide)) (over36.weak.weak.mp Seq.top) (ident _) (ident _))

def derive : Rule region (imp (here 64) (reads test)) := by
  have a := ((Seq.mp.liftTree trans).mp r).mp Seq.top
  exact (together (together a (together descend compare)) (together notZero more)).intro.intro.proof

end LimitTest

def vacuum : Rule region (imp (here 4) (reads (vacuous 4))) := by
  have a : Seq [] (all 64 (imp region (imp (here 64) (reads (vacuous 64))))) :=
    ⟨Tree.generalize 64 LimitTest.vacuum.intro.intro.proof⟩
  exact (a.inst 4 (by decide)).proof

def limit : Rule (space 250) (imp (mem 64 250)
    (reads (OpenB.read (B.EmbeddingFormula.limit (64 : Fin 140))))) := by
  let p := OpenB.read (B.EmbeddingFormula.limit (64 : Fin 140))
  have t : Seq [here 64,region] (reads LimitTest.test) := ⟨LimitTest.derive⟩
  have a := Canonical.convert (reads LimitTest.test) (reads p)
    (by decide +kernel) (by decide +kernel) (by rfl)
  exact ((Seq.mp.liftTree a).mp t).intro.intro.proof

end LTF.UG2.Absolute
