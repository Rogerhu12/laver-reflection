import LTF.UG3.CodeBound
import LTF.UG3.SyntaxTest
import LTF.UG3.Synchrony

/-! A common ambient set for all internal arities. The bounds on
the two satisfaction tables need only the typing component of each. -/
namespace LTF.UG3.Bundled
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open AtomicClause (lang sat₀ sat₁ maps raw bundle)
open TruthBound (stage)
open CodeClosure (above fresh natAt)
open Inward (sameIn RankInputs)
open TableTest (atR pair three SameAt)
set_option maxRecDepth 16384

def base := conj stage (conj Natural.hypotheses (conj (Natural.tests 200)
  (ex 8 Syntax.closedSet)))
def data := conj base (three 3 4 5)
def here := conj base (atR 3)
def pairClause := conj lang sat₀
def witness := ex 7 (ex 8 pairClause)
def full := ex 7 (ex 8 (ex 9 bundle))
def truth := all 6 (imp (natAt 6) witness)
def accurate := all 6 (imp (natAt 6) full)
def element := conj (maps 5 3 4) accurate

def prepare : Rule stage (imp above base) := by
  let Γ := [above,stage]
  have h : Seq Γ stage := Seq.top.weak
  have t : Seq Γ (imp stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have v : Seq Γ (Inward.ambient 200) := Seq.pair (t.mp h) (Alpha.convert (t.mp h) (by decide))
  have b := ((Seq.mp.liftTree CodeClosure.includes).mp h).mp Seq.top
  have n := ((Seq.mp.liftTree Natural.derive).mp v).mp b
  have f := ((Seq.mp.liftTree CodeClosure.close).mp h).mp Seq.top
  exact (Seq.pair h (Seq.pair (Seq.pair v n.first) (Seq.pair n f))).intro.intro.proof

variable {Γ : List Formula}
def langInside (h : Seq Γ base) (n : Seq Γ (natAt 6)) :
    Seq Γ (imp lang (atR 7)) :=
  (((Seq.mp.liftTree Syntax.bound).mp h.first).mp h.second.second.second).mp n

def satLeft (h : Seq Γ base) (v : Seq Γ (atR 3)) (n : Seq Γ (atR 6))
    (f : Seq Γ (atR 7)) : Seq Γ (imp sat₀ (atR 8)) :=
  ((Seq.mp.liftTree TruthBound.sat).mp h.first).mp (Seq.pair n (Seq.pair v f))

def satRight (h : Seq Γ base) (v : Seq Γ (atR 4)) (n : Seq Γ (atR 6))
    (f : Seq Γ (atR 7)) : Seq Γ (imp sat₁ (atR 9)) :=
  ((Seq.mp.liftTree TruthBound.sat').mp h.first).mp (Seq.pair n (Seq.pair v f))

def source := [natAt 6,atR 6,here]
def target := [natAt 6,atR 6,data]

def srcBound : Seq source (imp pairClause (pair 7 8)) := by
  have h : Seq source here := Seq.top.weak.weak
  have g := langInside h.first (Seq.top : Seq source (natAt 6))
  have w : Seq (pairClause::source) pairClause := Seq.top
  have f := g.weak.mp w.first
  have s := satLeft h.first.weak h.second.weak (Seq.top.weak.weak : Seq (pairClause::source) (atR 6)) f
  exact (Seq.pair f (s.mp w.second)).intro

def tablesBound : Seq (atR 7::target) (imp bundle (pair 8 9)) := by
  let Γ := atR 7::target
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have n : Seq Γ (atR 6) := Seq.top.weak.weak
  have p := satLeft h.first h.second.first n Seq.top
  have q := satRight h.first h.second.second.first n Seq.top
  have t : Seq (bundle::Γ) bundle := Seq.top
  exact (Seq.pair (p.weak.mp t.second.first) (q.weak.mp t.second.second.first)).intro

def codesBound : Seq target (imp (ex 8 (ex 9 bundle)) (atR 7)) := by
  have h : Seq target data := Seq.top.weak.weak
  have g := langInside h.first (Seq.top : Seq target (natAt 6))
  have w : Seq (bundle::target) bundle := Seq.top
  exact (Height.unpack [8,9] (g.weak.mp w.first) (by decide)).intro

def mapsRead (u : RankInputs) : Rule data (sameIn 200 (maps 5 3 4)) := by
  have h : Seq [data] data := Seq.top
  have m := (Seq.mp.liftTree u.maps200).mp h.first.second.first.first.first
  have k : Seq [data] (imp (atR 5) (imp (atR 3) (sameIn 200 (maps 5 3 4)))) :=
    ((m.inst 5 (by decide)).inst 3 (by decide)).inst 4 (by decide)
  exact ((k.mp h.second.second.second).mp h.second.first).intro.proof

end LTF.UG3.Bundled
