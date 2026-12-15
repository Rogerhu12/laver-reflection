import LTF.UG3.BoundedTests

/-! Both directions of the cut condition are absolute. An exit has
    two witnesses. The first belongs to the cut, while the second
    lies in the ambient set as a coordinate of a pair in the graph. -/
namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Descent (edge)
open Relativize (rel Same)
open Narrow (motion exitAt out fresh)
set_option maxRecDepth 8192

def ctx := [Narrow.le 100 201,mem 100 200,coverHyp]
private def entry (x y : Nat) := imp (conj (Endpoint.trans 200) (mem 203 200))
  (imp (edge 203 x y) (conj (mem x 200) (mem y 200)))

private def edgeBound : Tree (entry 102 103) := by
  have a : Seq [] (entry 102 103) :=
    ((((Seq.mp.liftTree components).inst 200 (by decide)).inst 203 (by decide)).inst
      102 (by decide)).inst 103 (by decide)
  exact a.proof

private def getSpace {Γ : List Formula} (h : Seq Γ coverHyp) : Space Γ 200 :=
  space h.first.first h.first.second (by decide) (by decide) (by decide) (by decide)

private def moving : Same ctx 200 (motion 203) := by
  have t : Seq ctx coverHyp := Seq.top.weak.weak
  have p : Seq ctx (mem 100 200) := Seq.top.weak
  have d : Seq ctx (imp (conj (mem 101 100) (neg (edge 203 101 101))) (mem 101 200)) :=
    Seq.intro (((getSpace t).down p).weak.mp Seq.top.first)
  have a : Same (mem 101 100::mem 101 200::ctx) 200 (edge 203 101 101) :=
    edgeTest (by constructor <;> decide) t.first.weak.weak t.second.second.second.weak.weak
      Seq.top.weak Seq.top.weak
  exact Relativize.underEx (Relativize.member 200 101 100) (Relativize.deny a) d
    (fresh (by decide))

private def lastWitness : Same (mem 102 200::ctx) 200 (ex 103 (exitAt 203)) := by
  let Γ := mem 102 200::ctx
  have t : Seq Γ coverHyp := Seq.top.weak.weak.weak
  have u := (Seq.mp.liftTree edgeBound).mp (Seq.pair t.first.first t.second.second.second)
  have d : Seq Γ (imp (exitAt 203) (mem 103 200)) :=
    Seq.intro (u.weak.mp Seq.top.second.first).second
  have a : Same (mem 102 100::mem 103 200::Γ) 200 (edge 203 102 103) :=
    edgeTest (by constructor <;> decide) t.first.weak.weak t.second.second.second.weak.weak
      Seq.top.weak.weak Seq.top.weak
  exact Relativize.underEx (Relativize.member 200 102 100)
    (Relativize.both a (Relativize.deny (Relativize.member 200 103 100))) d
      (fresh (by decide))

private def exits : Same ctx 200 (out 203) := by
  have t : Seq ctx coverHyp := Seq.top.weak.weak
  have p : Seq ctx (mem 100 200) := Seq.top.weak
  have a : Seq ctx (imp (ex 103 (exitAt 203)) (mem 102 200)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact ((getSpace t).down p).weak.weak.mp Seq.top.first
  have fr : Fresh 102 ctx := fresh (by decide)
  exact Relativize.existential lastWitness (Relativize.findsWhen _ a fr) fr

def cuts : Rule coverHyp (iff (Small.cuts 201 203) (rel 200 (Small.cuts 201 203))) := by
  have h : Seq [coverHyp] coverHyp := Seq.top
  have k : Seq [coverHyp] (imp (Narrow.le 100 201) (mem 100 200)) :=
    either ((getSpace h).down h.second.first) (byEq h.second.first (by decide))
  have x : Same ctx 200 (imp (motion 203) (out 203)) :=
    Relativize.implication moving exits.weak
  have a : Same [mem 100 200,coverHyp] 200 (Narrow.le 100 201) := Relativize.same _
  exact (Relativize.underAll a x k (fresh (by decide))).intro.proof

end LTF.UG3.Inward
