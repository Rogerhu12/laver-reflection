import LTF.UG3.Constructors

/-! Relativize generation for an arbitrary candidate set of codes.
Only the two inputs to a binary constructor are required to lie in
the stage. The third variable is covered by constructor closure. -/
namespace LTF.UG3.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open CodeClosure (fresh)
open Labels (constructorTest)
open Inward (sameIn RankInputs)
open TruthBound (stage)
open Natural (hypotheses)
open TableTest (atR pair three SameAt)
open Three (tag notCode)
set_option maxRecDepth 8192

def atom := imp (neg (tag 0 52 50 51)) (tag 1 52 50 51)
def guard (a b : Nat) (p : Formula) := conj (mem 50 a) (conj (mem 51 b) p)
def clause (a b g : Nat) (p : Formula) :=
  all 50 (all 51 (all 52 (imp (guard a b p) (mem 52 g))))
def unary (g : Nat) := all 51 (all 52 (imp (conj (mem 51 g) notCode) (mem 52 g)))
def generated (g : Nat) := conj (clause 6 6 g atom)
  (conj (unary g) (conj (clause g g g (tag 3 52 50 51)) (clause 6 g g (tag 4 52 50 51))))
def reads (p : Formula) := all 50 (all 51 (imp (pair 50 51) (all 52 (constructorTest p))))
def params := conj stage (conj hypotheses (pair 6 7))

private def atomic (u : RankInputs) : Rule params (reads atom) := by
  let Γ := [pair 50 51,params]
  have h : Seq Γ params := Seq.top.weak
  have e := (((Seq.mp.liftTree (Labels.equality u)).mp h.first).mp h.second.first).spec.spec
  have m := (((Seq.mp.liftTree (Labels.membership u)).mp h.first).mp h.second.first).spec.spec
  have a := (e.mp (Seq.top : Seq Γ (pair 50 51))).spec
  have b := (m.mp (Seq.top : Seq Γ (pair 50 51))).spec
  have r : Seq (atR 52::Γ) (sameIn 200 atom) := TableTest.implies
    (Relativize.deny (a.second.weak.mp Seq.top)) (b.second.weak.mp Seq.top)
  have t := Seq.pair (Inward.either a.first b.first) r.intro
  exact (Seq.gen 50 (Seq.gen 51 (Seq.gen 52 t (fresh (by decide))).intro
    (fresh (by decide))) (fresh (by decide))).intro.proof

private def ternary {a b : Nat} {p : Formula} (d : Rule params (reads p))
    (e : Seq [params] (pair a b)) :
    Seq [params] (sameIn 200 (clause a b 7 p)) := by
  have h : Seq [params] params := Seq.top
  have s := h.second.first.first
  have v := Inward.space s.first s.second (by decide) (by decide) (by decide) (by decide)
  have t := ((Seq.mp.liftTree d).mp h).spec.spec
  have r : Seq [params] (imp (guard a b p) (three 50 51 52)) := by
    have w : Seq [guard a b p,params] (guard a b p) := Seq.top
    have l := (v.weak.down e.first.weak).mp w.first
    have j := (v.weak.down e.second.weak).mp w.second.first
    have k := (t.weak.mp (Seq.pair l j)).spec.first.mp w.second.second
    exact (Seq.pair l (Seq.pair j k)).intro
  let Γ := [atR 52,atR 51,atR 50,params]
  have q : Seq Γ (pair 50 51) := Seq.pair Seq.top.weak.weak Seq.top.weak
  have m : SameAt Γ p := (t.weak.weak.weak.mp q).spec.second.mp Seq.top
  have f : SameAt Γ (guard a b p) :=
    TableTest.both (Relativize.member _ _ _) (TableTest.both (Relativize.member _ _ _) m)
  exact TableTest.allThree (TableTest.implies f (Relativize.member _ _ _)) r
    (fresh (by decide)) (fresh (by decide)) (fresh (by decide))

private def unitTest (u : RankInputs) : Seq [params] (sameIn 200 (unary 7)) := by
  have h : Seq [params] params := Seq.top
  have s := h.second.first.first
  have v := Inward.space s.first s.second (by decide) (by decide) (by decide) (by decide)
  have t := (((Seq.mp.liftTree (Labels.negation u)).mp h.first).mp h.second.first).spec
  have r : Seq [params] (imp (conj (mem 51 7) notCode) (pair 51 52)) := by
    have w : Seq [conj (mem 51 7) notCode,params] (conj (mem 51 7) notCode) := Seq.top
    have j := (v.weak.down h.second.second.second.weak).mp w.first
    exact (Seq.pair j ((t.weak.mp j).spec.first.mp w.second)).intro
  let Γ := [atR 52,atR 51,params]
  have m : SameAt Γ notCode := (t.weak.weak.mp Seq.top.weak).spec.second.mp Seq.top
  have f : SameAt Γ (conj (mem 51 7) notCode) := TableTest.both (Relativize.member _ _ _) m
  exact TableTest.allTwo (TableTest.implies f (Relativize.member _ _ _)) r
    (fresh (by decide)) (fresh (by decide))

def atSeven (u : RankInputs) : Rule params (sameIn 200 (generated 7)) := by
  have h : Seq [params] params := Seq.top
  have e := h.second.second
  have a := ternary (a:=6) (b:=6) (atomic u) (Seq.pair e.first e.first)
  have c := ((Seq.mp.liftTree (Labels.arrow u)).mp h.first).mp h.second.first
  have d := ((Seq.mp.liftTree (Labels.binder u)).mp h.first).mp h.second.first
  have i := ternary (a:=7) (b:=7) (p:=tag 3 52 50 51) c.intro.proof (Seq.pair e.second e.second)
  have j := ternary (a:=6) (b:=7) (p:=tag 4 52 50 51) d.intro.proof e
  exact (TableTest.both a (TableTest.both (unitTest u) (TableTest.both i j))).intro.proof

end LTF.UG3.Syntax
