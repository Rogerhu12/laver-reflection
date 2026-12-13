import LTF.UG3.CheckSlots

/-! The two witnesses in a candidate are bounded jointly. The value
at the new rank is bounded first. Its bound then places the graph
of the elementary map inside the same outer level. -/
namespace LTF.UG3.Inward.Comparison
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Relativize (Same)
open Ranks (fresh)
open TruthBound (stage)
open CodeClosure (above)
set_option maxRecDepth 16384

def elem := OpenB.read (B.EmbeddingFormula.elementary (74 : Fin 120) 68 73)
def graphBound := imp (mem 68 200) (imp (mem 73 200) (imp elem (mem 74 200)))
def recognizes := imp above (imp (mem 68 200) (imp (mem 73 200)
  (imp (mem 74 200) (sameIn 200 elem))))
def premise := conj stage (conj above (conj (mem 68 200) (mem 119 200)))
private def output := conj candidateLimit
  (conj candidateRank (conj elem (Small.agreesAt 68 119 74)))

private def bounded (inside : Rule stage graphBound) : Rule premise (imp (mem 106 200)
    (imp output (twoPoints 200 73 74))) := by
  let Γ := [output,mem 106 200,premise]
  have h : Seq Γ premise := Seq.top.weak.weak
  have p : Seq Γ output := Seq.top
  have k := (((Seq.mp.liftTree candidateValue).mp h.first).mp Seq.top.weak).mp p.first
  have a := k.mp p.second.first
  have t := ((Seq.mp.liftTree inside).mp h.first).mp h.second.second.first
  have b := (t.mp a).mp p.second.second.first
  exact (Seq.pair a b).intro.intro.intro.proof

private def atImages (u : RankInputs) (test : Rule stage recognizes) :
    Rule premise (imp (mem 106 200) (imp (mem 73 200)
      (imp (mem 74 200) (sameIn 200 output)))) := by
  let Γ := [mem 74 200,mem 73 200,mem 106 200,premise]
  have h : Seq Γ premise := Seq.top.weak.weak.weak
  have a := ((Seq.mp.liftTree checkLimit).mp h.first).mp Seq.top.weak.weak
  have b := (((Seq.mp.liftTree (checkRank u)).mp h.first).mp Seq.top.weak.weak).mp Seq.top.weak
  have w := ((Seq.mp.liftTree test).mp h.first).mp h.second.first
  have c := ((w.mp h.second.second.first).mp Seq.top.weak).mp Seq.top
  have v := (Seq.mp.liftTree ambientAt).mp h.first
  have d := ((((Seq.mp.liftTree agreement).mp v).mp h.second.second.first).mp
    h.second.second.second).mp Seq.top
  have x : Same Γ 200 (conj elem (Small.agreesAt 68 119 74)) := Relativize.both c d.weak
  have y : Same Γ 200 output := Relativize.both a (Relativize.both b.weak x.weak.weak)
  exact y.intro.intro.intro.intro.proof

def candidateTests (u : RankInputs) (inside : Rule stage graphBound)
    (test : Rule stage recognizes) : Rule premise candidates := by
  let Γ := [mem 106 200,premise]
  have h : Seq Γ premise := Seq.top.weak
  have a := ((Seq.mp.liftTree (bounded inside)).mp h).mp Seq.top
  have t := ((Seq.mp.liftTree (atImages u test)).mp h).mp Seq.top
  have d : Same (mem 74 200::mem 73 200::Γ) 200 output :=
    (t.weak.weak.mp Seq.top.weak).mp Seq.top
  have y := Ranks.exBoth a d (fresh (by decide +kernel)) (fresh (by decide +kernel))
  exact (Seq.gen 106 y.intro (fresh (by decide +kernel))).intro.proof

def testOn (u : RankInputs) (inside : Rule stage graphBound)
    (test : Rule stage recognizes) : Rule premise (imp (mem 27 200)
      (sameIn 200 (Small.testOn 68 119))) := by
  let Γ := [mem 27 200,premise]
  have h : Seq Γ premise := Seq.top.weak
  have a := (Seq.mp.liftTree ambientAt).mp h.first
  have p : Seq Γ atCut := Seq.pair a (Seq.pair h.second.second.second Seq.top)
  have b := (Seq.mp.liftTree (candidateTests u inside test)).mp h
  exact (((Seq.mp.liftTree evaluate).mp p).mp b).intro.intro.proof

end LTF.UG3.Inward.Comparison
