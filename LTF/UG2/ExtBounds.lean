import LTF.UG2.Extension

/-! Rank estimates for the graph extension. The ordinary range is in
V_eta, but eta itself is not. The first power set accommodates both. -/
namespace LTF.UG2.Extension
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open LTF.U1.Junk (clearSlots)
open RankRule (sub)
open Descent (edge)
set_option maxRecDepth 8192

def downClosed := LevelSubset.result.change 31 84
def powerClosed := RankPower.exactPower.change 31 84
def bounds := conj (neg (mem 27 30)) (conj (sub 30 91)
  (conj (mem 27 91) (conj (sub 90 91) (conj (Endpoint.trans 91)
    (conj (mem 91 84) (conj downClosed powerClosed))))))

private def source (i v : Nat) := ((conj OpenB.low OpenB.domainStage).change 1 i).change 3 v

private def lowerSource : Rule layered (source 27 30) := by
  have h : Seq [layered] layered := Seq.top
  have m := h.second.first
  have t := h.second.second
  have a : Seq [layered] (source 27 30) :=
    align (Seq.pair m.first t.first) (by decide)
  exact a.intro.proof

private def middleSource : Rule layered (source 90 91) := by
  have h : Seq [layered] layered := Seq.top
  have m := h.second.first
  have t := h.second.second
  have b : Seq [layered] (source 90 91) :=
    align (Seq.pair m.second.second t.second.first) (by decide)
  exact b.intro.proof

private def outerSource : Rule layered (source 82 84) := by
  have h : Seq [layered] layered := Seq.top
  have l := h.first.second.first
  have c : Seq [layered] (source 82 84) :=
    align (Seq.pair l.first l.second.second.second.second.first) (by decide)
  exact c.intro.proof

private def lowerMissing : Rule (source 27 30) (neg (mem 27 30)) := by
  have h : Seq [] (imp (source 27 30) (neg (mem 27 30))) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 HeightGap.domain))).inst 27
      (by decide)).inst 30 (by decide)
  exact h.proof

private def middleTrans : Rule (source 90 91) (Endpoint.trans 91) := by
  have h : Seq [] (imp (source 90 91) (Endpoint.trans 91)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst 90
      (by decide)).inst 91 (by decide)
  exact h.proof

private def middleFixed : Rule (source 90 91) (FixedCut.facts 90 91) := by
  have h : Seq [] (imp (source 90 91) (FixedCut.facts 90 91)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 FixedCut.domain))).inst 90
      (by decide)).inst 91 (by decide)
  exact h.proof

private def outerFixed : Rule (source 82 84) (FixedCut.facts 82 84) := by
  have h : Seq [] (imp (source 82 84) (FixedCut.facts 82 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 FixedCut.domain))).inst 82
      (by decide)).inst 84 (by decide)
  exact h.proof

private def outerInternal : Rule (source 82 84) (InternalCut.conclusion 84) := by
  have h : Seq [] (imp (source 82 84) (InternalCut.conclusion 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 InternalCut.domain))).inst 82
      (by decide)).inst 84 (by decide)
  exact h.proof

private def lowerSubset : Rule layered (sub 30 91) := by
  have h : Seq [layered] layered := Seq.top
  have tr := (Seq.mp.liftTree middleTrans).mp ((Seq.mp.liftTree middleSource).mp h)
  have inc : Seq [layered] (imp (mem 30 91) (sub 30 91)) :=
    Alpha.convert (tr.inst 30 (by decide)) (by decide)
  exact (inc.mp h.second.second.second.second.first).intro.proof

private def endpointMember : Rule layered (mem 27 91) := by
  have h : Seq [layered] layered := Seq.top
  have e : Seq [layered] (mem 27 90) :=
    h.first.second.second.second.second.second.second.second.second.first
  have fixed := (Seq.mp.liftTree middleFixed).mp ((Seq.mp.liftTree middleSource).mp h)
  have f : Seq [layered] (imp (mem 27 90) (mem 27 91)) :=
    fixed.first.inst 27 (by decide)
  exact (f.mp e).intro.proof

private def middleSubset : Rule layered (sub 90 91) := by
  have h : Seq [layered] layered := Seq.top
  have fixed := (Seq.mp.liftTree middleFixed).mp ((Seq.mp.liftTree middleSource).mp h)
  have y : Seq [layered] (sub 90 91) := Alpha.convert fixed.first (by decide)
  exact y.intro.proof

def recover : Rule layered bounds := by
  have h : Seq [layered] layered := Seq.top
  have a := (Seq.mp.liftTree lowerMissing).mp ((Seq.mp.liftTree lowerSource).mp h)
  have b := (Seq.mp.liftTree middleSource).mp h
  have c := (Seq.mp.liftTree outerSource).mp h
  have t := (Seq.mp.liftTree middleTrans).mp b
  have d := ((Seq.mp.liftTree outerFixed).mp c).second.first
  have p := ((Seq.mp.liftTree outerInternal).mp c).first
  exact (Seq.pair a (Seq.pair ((Seq.mp.liftTree lowerSubset).mp h)
    (Seq.pair ((Seq.mp.liftTree endpointMember).mp h)
      (Seq.pair ((Seq.mp.liftTree middleSubset).mp h)
        (Seq.pair t (Seq.pair h.second.second.second.second.second
          (Seq.pair d p))))))).intro.proof

private def power (x y : Nat) := conj (mem y 84) (all 55 (iff (mem 55 y) (sub 55 x)))
def tower := conj (power 91 60) (conj (power 60 61) (power 61 62))

private def climbOne : Rule powerClosed (all 60 (imp (mem 60 84) (ex 61 (power 60 61)))) := by
  have h : Seq [powerClosed] powerClosed := Seq.top
  exact (Alpha.convert h (q := all 60 (imp (mem 60 84) (ex 61 (power 60 61))))
    (by decide)).intro.proof

def climb : Rule bounds (ex 60 (ex 61 (ex 62 tower))) := by
  have h : Seq [bounds] bounds := Seq.top
  have l := h.second.second.second.second.second
  have p := l.second.second
  have a : Seq [bounds] (imp (mem 91 84) (ex 60 (power 91 60))) := by
    have d : Seq [bounds] (imp (mem 91 84) (ex 62 (power 91 62))) := p.inst 91 (by decide)
    exact Alpha.convert d (by decide)
  have b := (Seq.mp.liftTree climbOne).mp p
  have c : Seq [bounds] (imp (mem 61 84) (ex 62 (power 61 62))) := p.inst 61 (by decide)
  have r : Seq [bounds] (ex 60 (ex 61 (ex 62 tower))) := by
    apply Seq.obtainEx (a.mp l.first) _ (clearSlots (by decide)) (by decide)
    have x : Seq [power 91 60,bounds] (power 91 60) := Seq.top
    apply Seq.obtainEx (b.spec.weak.mp x.first) _ (clearSlots (by decide)) (by decide)
    have y : Seq [power 60 61,power 91 60,bounds] (power 60 61) := Seq.top
    apply Seq.obtainEx (c.weak.weak.mp y.first) _ (clearSlots (by decide)) (by decide)
    exact Seq.witness 60 (Seq.witness 61 (Seq.witness 62
      (Seq.pair x.weak.weak (Seq.pair y.weak Seq.top))))
  exact r.intro.proof

def hold : Rule tower covers := by
  have t : Seq [tower] tower := Seq.top
  have a := Seq.gen 55 t.second.first.second.spec.second (clearSlots (by decide))
  have b := Seq.gen 55 t.second.second.second.spec.second (clearSlots (by decide))
  exact (Seq.pair a b).intro.proof

def small : Rule (conj bounds (conj tower graph)) (mem 63 84) := by
  let p := conj bounds (conj tower graph)
  have h : Seq [p] p := Seq.top
  have s := h.first.second.second.second.second.second.second.first
  have a : Seq [p] (imp (mem 62 84) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 84)))) := s.inst 62 (by decide)
  have b : Seq [p] (imp (all 34 (imp (mem 34 63) (mem 34 62))) (mem 63 84)) :=
    (a.mp h.second.first.second.second.first).inst 63 (by decide)
  have cut : Seq [p] (all 0 (imp (mem 0 63) (mem 0 62))) :=
    Seq.gen 0 (Seq.intro (h.second.second.spec.first.weak.mp Seq.top).first)
      (clearSlots (by decide))
  have u : Seq [p] (imp (mem 34 63) (mem 34 62)) := cut.inst 34 (by decide)
  exact (b.mp (Seq.gen 34 u (clearSlots (by decide)))).intro.proof

end LTF.UG2.Extension
