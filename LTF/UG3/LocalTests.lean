import LTF.UG3.CutTests
import LTF.UG3.Absolute

/-! Transfer the bounded parts of the certificate under the original
    names, including the trace on the entire square. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same)
open Height (D j K V small i)
set_option maxRecDepth 8192

def places (r d v b g a : Nat) := conj (ambient r) (conj (mem d r)
  (conj (mem v r) (conj (mem b r) (conj (mem g r) (mem a r)))))
def sameIn (r : Nat) (p : Formula) := iff p (rel r p)
def basic (r d v b g a : Nat) :=
  conj (sameIn r (RankHeight.ordinal b))
    (conj (sameIn r (Small.covers d b g))
      (conj (sameIn r (Small.cuts d g))
        (sameIn r (Height.describes v a g))))
private def here := places 200 201 204 202 203 205
private def atHere := basic 200 201 204 202 203 205

private def ord : Rule coverHyp (sameIn 200 (RankHeight.ordinal 202)) := by
  have h : Seq [coverHyp] coverHyp := Seq.top
  have a : Seq [coverHyp] (imp (conj (Endpoint.trans 200) (mem 202 200))
      (iff (Three.ordinalIn 200 202) (RankHeight.ordinal 202))) :=
    ((Seq.mp.liftTree (.generalize 4 (.generalize 61 Three.absolute))).inst
      200 (by decide)).inst 202 (by decide)
  have t := a.mp (Seq.pair h.first.first h.second.second.first)
  have d : Same [coverHyp] 200 (RankHeight.ordinal 202) :=
    Alpha.convert (Seq.pair t.second t.first) (by decide)
  exact d.intro.proof

private def build : Rule here atHere := by
  have h : Seq [here] here := Seq.top
  have w := h.second.second.second
  have p : Seq [here] coverHyp :=
    Seq.pair h.first (Seq.pair h.second.first (Seq.pair w.first w.second.first))
  have q := Seq.pair h.first (Seq.pair h.second.second.first
    (Seq.pair w.second.second w.second.first))
  have u : Seq [here] (imp (conj (ambient 200) (conj (mem 204 200)
      (conj (mem 205 200) (mem 203 200)))) (sameIn 200 (Height.describes 204 205 203))) :=
    ((Seq.mp.liftTree (.generalize 201 (.generalize 202 describes))).inst 204
      (by decide)).inst 205 (by decide)
  exact (Seq.pair ((Seq.mp.liftTree ord).mp p)
    (Seq.pair ((Seq.mp.liftTree covers).mp p)
      (Seq.pair ((Seq.mp.liftTree cuts).mp p) (u.mp q)))).intro.proof

private def universal := Tree.generalize 200 (.generalize 201 (.generalize 204
  (.generalize 202 (.generalize 203 (.generalize 205 build)))))

def lower : Rule (places 30 116 117 small 119 118) (basic 30 116 117 small 119 118) := by
  have d : Seq [] (imp (places 30 116 117 small 119 118) (basic 30 116 117 small 119 118)) :=
    ((((((Seq.mp.liftTree universal).inst 30 (by decide)).inst 116 (by decide)
      ).inst 117 (by decide)).inst small (by decide)
      ).inst 119 (by decide)).inst 118 (by decide)
  exact d.proof

def larger : Rule (places 91 116 117 small 119 118) (basic 91 116 117 small 119 118) := by
  have d : Seq [] (imp (places 91 116 117 small 119 118) (basic 91 116 117 small 119 118)) :=
    ((((((Seq.mp.liftTree universal).inst 91 (by decide)).inst 116 (by decide)
      ).inst 117 (by decide)).inst small (by decide)
      ).inst 119 (by decide)).inst 118 (by decide)
  exact d.proof

def image : Rule (places 107 i V j K Height.B) (basic 107 i V j K Height.B) := by
  have d : Seq [] (imp (places 107 i V j K Height.B) (basic 107 i V j K Height.B)) :=
    ((((((Seq.mp.liftTree universal).inst 107 (by decide)).inst i (by decide)
      ).inst V (by decide)).inst j (by decide)
      ).inst K (by decide)).inst Height.B (by decide)
  exact d.proof

end LTF.UG3.Inward
