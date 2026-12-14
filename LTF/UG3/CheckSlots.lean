import LTF.UG3.RankValue
import LTF.UG3.CodeBound

/-! The graph comparisons use unrestricted outputs. Membership
descent bounds either endpoint, so every possible disagreement
already occurs inside the transitive set. -/
namespace LTF.UG3.Inward.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (edge)
open Relativize (Same rel)
open Ranks (fresh)
set_option maxRecDepth 8192

def ambientAt : Rule TruthBound.stage (ambient 200) := by
  have h : Seq [] (imp TruthBound.stage (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have v : Seq [TruthBound.stage] (Endpoint.trans 200) := ⟨h.proof⟩
  have w : Seq [TruthBound.stage] (transitive 200) := Alpha.convert v (by decide)
  exact (Seq.pair v w).intro.proof

private def values (g x y : Nat) := imp (conj (Endpoint.trans 200) (mem g 200))
  (imp (edge g x y) (conj (mem x 200) (mem y 200)))
private def oldValue : Tree (values 119 104 105) := by
  have d := Seq.mp.liftTree (Δ:=[]) components
  exact ((((d.inst 200 (by decide)).inst 119 (by decide)).inst 104 (by decide)).inst 105
    (by decide)).proof
private def newValue : Tree (values 74 104 105) := by
  have d := Seq.mp.liftTree (Δ:=[]) components
  exact ((((d.inst 200 (by decide)).inst 74 (by decide)).inst 104 (by decide)).inst 105
    (by decide)).proof
private def indexValue : Tree (values 119 27 106) := by
  have d := Seq.mp.liftTree (Δ:=[]) components
  exact ((((d.inst 200 (by decide)).inst 119 (by decide)).inst 27 (by decide)).inst 106
    (by decide)).proof
private def uniqueValue : Tree (values 119 27 109) := by
  have d := Seq.mp.liftTree (Δ:=[]) components
  exact ((((d.inst 200 (by decide)).inst 119 (by decide)).inst 27 (by decide)).inst 109
    (by decide)).proof

private def cell := iff (edge 119 104 105) (edge 74 104 105)
private def row : Rule (ambient 200) (imp (mem 119 200) (imp (mem 74 200)
    (imp (mem 104 200) (sameIn 200 (all 105 cell))))) := by
  let Γ := [mem 104 200,mem 74 200,mem 119 200,ambient 200]
  have u : Seq Γ (ambient 200) := Seq.top.weak.weak.weak
  have a : Seq Γ (mem 119 200) := Seq.top.weak.weak
  have b : Seq Γ (mem 74 200) := Seq.top.weak
  have x : Seq Γ (mem 104 200) := Seq.top
  have l := (Seq.mp.liftTree oldValue).mp (Seq.pair u.first a)
  have r := (Seq.mp.liftTree newValue).mp (Seq.pair u.first b)
  have m : Seq Γ (imp (edge 119 104 105) (mem 105 200)) :=
    Seq.intro (l.weak.mp Seq.top).second
  have n : Seq Γ (imp (edge 74 104 105) (mem 105 200)) :=
    Seq.intro (r.weak.mp Seq.top).second
  let Δ := mem 105 200::Γ
  have p : Same Δ 200 (edge 119 104 105) :=
    edgeTest (by constructor <;> decide) u.weak a.weak x.weak Seq.top
  have q : Same Δ 200 (edge 74 104 105) :=
    edgeTest (by constructor <;> decide) u.weak b.weak x.weak Seq.top
  have t := Relativize.universal (Relativize.equivalence p q)
    (boundIff m n (fresh (by decide))) (fresh (by decide))
  exact t.intro.intro.intro.intro.proof

def agreement : Rule (ambient 200) (imp (mem 68 200) (imp (mem 119 200)
    (imp (mem 74 200) (sameIn 200 (Small.agreesAt 68 119 74))))) := by
  let Γ := [mem 74 200,mem 119 200,mem 68 200,ambient 200]
  have u : Seq Γ (ambient 200) := Seq.top.weak.weak.weak
  have a : Seq Γ (mem 119 200) := Seq.top.weak
  have b : Seq Γ (mem 74 200) := Seq.top
  have x : Seq Γ (mem 68 200) := Seq.top.weak.weak
  have v : Seq Γ (imp (mem 104 68) (mem 104 200)) := (Ranks.room u.first).down x
  have h := (((Seq.mp.liftTree row).mp u).mp a).mp b
  have d : Same (mem 104 200::Γ) 200 (all 105 cell) := h.weak.mp Seq.top
  have k := Relativize.underAll (Relativize.member 200 104 68) d.weak v (fresh (by decide))
  exact k.intro.intro.intro.intro.proof

def atCut := conj (ambient 200) (conj (mem 119 200) (mem 27 200))
private def single := all 109 (imp (edge 119 27 109) (eq 109 106))
private def uniqueTest : Rule atCut (sameIn 200 single) := by
  have h : Seq [atCut] atCut := Seq.top
  have t := (Seq.mp.liftTree uniqueValue).mp (Seq.pair h.first.first h.second.first)
  have a : Seq [atCut] (imp (edge 119 27 109) (mem 109 200)) :=
    Seq.intro (t.weak.mp Seq.top).second
  have p : Same [mem 109 200,atCut] 200 (edge 119 27 109) :=
    edgeTest (by constructor <;> decide) h.first.weak h.second.first.weak h.second.second.weak Seq.top
  exact (Relativize.underAll p (Relativize.equal 200 109 106) a (fresh (by decide))).intro.proof

def candidates := all 106 (imp (mem 106 200) (sameIn 200 (Small.candidate 68 119)))
def evaluate : Rule atCut (imp candidates (sameIn 200 (Small.testOn 68 119))) := by
  let Γ := [candidates,atCut]
  have h : Seq Γ atCut := Seq.top.weak
  have e : Seq Γ candidates := Seq.top
  have t := (Seq.mp.liftTree indexValue).mp (Seq.pair h.first.first h.second.first)
  have a : Seq Γ (imp (edge 119 27 106) (mem 106 200)) :=
    Seq.intro (t.weak.mp Seq.top).second
  let Δ := mem 106 200::Γ
  have p : Same Δ 200 (edge 119 27 106) :=
    edgeTest (by constructor <;> decide) h.first.weak h.second.first.weak h.second.second.weak Seq.top
  have y : Same Δ 200 single := (Seq.mp.liftTree uniqueTest).mp h.weak
  have k : Same Δ 200 (Small.candidate 68 119) := e.spec.weak.mp Seq.top
  have d := Relativize.both y k.weak
  exact (Relativize.underAll p d.weak a (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG3.Inward.Comparison
