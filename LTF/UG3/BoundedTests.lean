import LTF.UG3.EdgeBound
import LTF.UG3.Reflect

/-! The graph and both test parameters belong to one transitive
    ambient set. A query with a negative answer uses the reverse
    direction of the entry equivalence. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Height (cell memberOfValue inSquare)
open Relativize (Same rel)
set_option maxRecDepth 8192

private theorem fresh {i Γ} (f : clear i Γ = true) : Fresh i Γ := by
  intro p h
  simpa using List.all_eq_true.mp f p h

def coverHyp := conj (ambient 200) (conj (mem 201 200) (conj (mem 202 200) (mem 203 200)))
def cEntry := edge 203 27 2
def cTest := conj cEntry (mem 2 202)
def cover := Small.covers 201 202 203
def covers : Rule coverHyp (iff cover (rel 200 cover)) := by
  let Γ := [mem 27 201,mem 27 200,coverHyp]
  have s : Seq [coverHyp] coverHyp := Seq.top
  have u := space s.first.first s.first.second (by decide) (by decide) (by decide) (by decide)
  have h : Seq Γ coverHyp := Seq.top.weak.weak
  have e : Seq (mem 2 200::Γ) (mem 27 200) := Seq.top.weak.weak
  have k : Same (mem 2 200::Γ) 200 cEntry :=
    edgeTest (by constructor <;> decide) h.first.weak h.second.second.second.weak e Seq.top
  have t : Seq Γ (imp cTest (mem 2 200)) :=
    Seq.intro ((u.weak.weak.down h.second.second.first).weak.mp Seq.top.second)
  have v := Relativize.underEx k (Relativize.member 200 2 202) t (fresh (by decide))
  exact (Relativize.underAll (Relativize.member 200 27 201) v
    (u.down s.second.first) (fresh (by decide))).intro.proof

def trace := Height.describes 201 202 203
def testing := [inSquare 201,mem 16 200,mem 15 200,coverHyp]
private def visible : Same testing 200 (memberOfValue 203) := by
  have h : Seq testing coverHyp := Seq.top.weak.weak.weak
  have a : Seq testing (mem 15 200) := Seq.top.weak.weak
  let p := conj (edge 203 15 18) (mem 16 18)
  have w : Seq testing (imp (conj (Endpoint.trans 200) (mem 203 200))
      (imp (edge 203 15 18) (conj (mem 15 200) (mem 18 200)))) :=
    ((((Seq.mp.liftTree components).inst 200 (by decide)).inst 203 (by decide)).inst
      15 (by decide)).inst 18 (by decide)
  have v := w.mp (Seq.pair h.first.first h.second.second.second)
  have d : Seq testing (imp p (mem 18 200)) := Seq.intro (v.weak.mp Seq.top.first).second
  have e : Same (mem 18 200::testing) 200 (edge 203 15 18) :=
    edgeTest (by constructor <;> decide) h.first.weak h.second.second.second.weak a.weak Seq.top
  exact Relativize.underEx e (Relativize.member 200 16 18) d (fresh (by decide))

private def oneCell : Same testing 200 (iff (cell 202) (memberOfValue 203)) := by
  have h : Seq testing coverHyp := Seq.top.weak.weak.weak
  have e : Same testing 200 (cell 202) := edgeTest (by constructor <;> decide)
    h.first h.second.second.first Seq.top.weak.weak Seq.top.weak
  exact Relativize.equivalence e visible

private def q := imp (inSquare 201) (iff (cell 202) (memberOfValue 203))
private def coverFirst : Rule coverHyp (Relativize.cover 200 15 (all 16 q)) := by
  let Γ := [Relativize.inside 200 15 (all 16 q),coverHyp]
  have h : Seq Γ coverHyp := Seq.top.weak
  have t : Seq Γ (Relativize.inside 200 15 (all 16 q)) := Seq.top
  have u := space h.first.first h.first.second (by decide) (by decide) (by decide) (by decide)
  have s : Seq Γ q := Seq.intro
    ((t.spec.weak.mp ((u.down h.second.first).weak.mp Seq.top.first)).spec.mp Seq.top)
  exact (Seq.gen 15 (Seq.gen 16 s (fresh (by decide))) (fresh (by decide))).intro.intro.proof

def describes : Rule coverHyp (iff trace (rel 200 trace)) := by
  let Γ := [mem 15 200,coverHyp]
  have h : Seq Γ coverHyp := Seq.top.weak
  have u := space h.first.first h.first.second (by decide) (by decide) (by decide) (by decide)
  have t : Seq Γ (imp (inSquare 201) (mem 16 200)) :=
    Seq.intro ((u.down h.second.first).weak.mp Seq.top.second)
  have z : Same Γ 200 (all 16 q) := Relativize.underAll (Relativize.same _)
    oneCell t (fresh (by decide))
  exact (Relativize.universal z (Seq.mp.liftTree coverFirst |>.mp Seq.top)
    (fresh (by decide))).intro.proof

end LTF.UG3.Inward
