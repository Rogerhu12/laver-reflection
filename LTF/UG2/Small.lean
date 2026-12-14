import LTF.UG2.Square
import LTF.UG2.Relation
import LTF.UG2.Layers

/-! G18. A small set realizing either answer to a cell test, and a
one-point graph on that set. All constructions take place in the original
rank level. The set to be tested need not itself belong to the level. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)
open Ordered (op)

set_option maxRecDepth 8192

private def pairs := (RankPair.result.change 31 D)
private def subsets := (LevelSubset.result.change 31 D)
private def supply := conj pairs subsets
private def rankSupply : Rule layered supply := by
  have u : Seq [Square.readyRank] Square.readyRank := Seq.top
  have p : Seq [Square.readyRank] (imp ((RankPair.input.change 30 27).change 31 D) pairs) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPair.derive))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have s : Seq [Square.readyRank] (imp ((LevelSubset.input.change 30 27).change 31 D)
      subsets) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 LevelSubset.derive))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have h : Seq [Square.readyRank] supply :=
    Seq.pair (p.mp u.first) (s.mp (Seq.pair u.first.first u.first.second.first))
  exact LTF.U1.cut Square.ranksAt (forgetOne RankRule.H (by decide +kernel) h.intro.proof)

private def singletonAt (a b : Nat) := conj (singleton b a 79) (mem b D)
private def point := all 123 (imp (mem 123 D) (ex 77 (singletonAt 123 77)))
private def singles : Rule pairs point := by
  let rep := Restriction.unordered 77 123 123 79
  let Γ := [mem 123 D,pairs]
  have h : Seq Γ pairs := Seq.top.weak
  have k : Seq Γ (imp (conj (mem 123 D) (mem 123 D))
      (ex 38 (conj (Restriction.unordered 38 123 123 16) (mem 38 D)))) :=
    (h.inst 123 (by decide +kernel)).inst 123 (by decide +kernel)
  have w : Seq Γ (ex 77 (conj rep (mem 77 D))) :=
    Alpha.convert (k.mp (Seq.pair Seq.top Seq.top)) (by decide +kernel)
  have m : Seq Γ (ex 77 (singletonAt 123 77)) := by
    apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := conj rep (mem 77 D)::Γ
    have z : Seq Δ (conj rep (mem 77 D)) := Seq.top
    have r := z.first.spec
    have j : Seq Δ (singleton 77 123 79) := by
      apply Seq.gen 79 _ (fresh (by decide +kernel))
      apply Seq.pair
      · apply Seq.intro
        have t : Seq (mem 79 77::Δ) (imp (neg (eq 79 123)) (eq 79 123)) :=
          r.first.weak.mp Seq.top
        exact Seq.raa (t.weak.mp Seq.top) Seq.top
      · exact Seq.intro (r.second.weak.mp (Seq.intro Seq.top.weak))
    exact Seq.witness 77 (Seq.pair j z.second)
  exact (Seq.gen 123 m.intro (fresh (by decide +kernel))).intro.proof

private def sample := all 0 (iff (mem 0 78) (conj (mem 0 77) (cell 47)))
private def choose : Tree (ex 78 sample) := by
  let p := cell 47
  let t := all p.domain (ex p.subset p.defining)
  have h : Seq [] t := ⟨Tree.omitBind t t.bound (.leaf (.separation p))⟩
  exact (Alpha.convert (h.inst 77 (by decide +kernel)) (q := ex 78 sample) (by decide +kernel)).proof

def code := conj (mem 78 D) (iff (cell 47) (cell 78))
private def pair := conj (mem 123 D) (Height.pairAt 123)
private def ctx := [sample,singletonAt 123 77,pair,subsets]
private def sampled : Seq ctx code := by
  have h : Seq ctx sample := Seq.top
  have t : Seq ctx (singletonAt 123 77) := Seq.top.weak
  have w : Seq ctx pair := Seq.top.weak.weak
  have s : Seq ctx subsets := Seq.top.weak.weak.weak
  have a : Seq ctx (imp (mem 77 D) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 77))) (mem 33 D)))) := s.inst 77 (by decide +kernel)
  have b : Seq ctx (imp (all 34 (imp (mem 34 78) (mem 34 77))) (mem 78 D)) :=
    (a.mp t.second).inst 78 (by decide +kernel)
  have r : Seq ctx (iff (mem 34 78) (conj (mem 34 77) (cell 47))) := h.inst 34 (by decide +kernel)
  have m := b.mp (Seq.gen 34 (Seq.intro (r.first.weak.mp Seq.top).first) (fresh (by decide +kernel)))
  have z : Seq ctx (iff (mem 123 77) (eq 123 123)) := t.first.inst 123 (by decide +kernel)
  have j : Seq ctx (iff (mem 123 78) (conj (mem 123 77) (cell 47))) := h.inst 123 (by decide +kernel)
  have u := z.second.mp (Seq.ax (.refl 123))
  apply Seq.pair m
  apply Seq.pair
  · apply Seq.intro
    have v := j.second.weak.mp (Seq.pair u.weak (Seq.top : Seq (cell 47::ctx) (cell 47)))
    exact Alpha.convert (Seq.witness 123 (Seq.pair v w.second.weak)) (by decide +kernel)
  · apply Seq.intro
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    have e : Seq ctx (iff (mem 7 78) (conj (mem 7 77) (cell 47))) := h.inst 7 (by decide +kernel)
    exact (e.first.weak.weak.mp Seq.top.first).second

private def atPair : Rule supply (imp (ex 123 pair) (ex 78 code)) := by
  have h : Seq [pair,supply] supply := Seq.top.weak
  have g := (Seq.mp.liftTree singles).mp h.first
  have y : Seq [pair,subsets] (imp (singletonAt 123 77) (ex 78 code)) :=
    (Seq.obtainEx (Seq.mp.liftTree choose) (Seq.witness 78 sampled)
      (fresh (by decide +kernel)) (by decide +kernel)).intro
  have a : Seq [pair,supply] (ex 78 code) := by
    apply Seq.obtainEx (g.spec.mp Seq.top.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (((Seq.mp.liftTree y.intro.intro.proof).mp h.second.weak).mp Seq.top.weak).mp Seq.top
  exact (Height.unpack [123] a (by decide +kernel)).intro.intro.proof

def sampleAt : Rule layered (tests D (ex 78 code)) := by
  let arg := conj supply (tests D (ex 123 pair))
  have h : Seq [inSquare D,arg] arg := Seq.top.weak
  have k := ((Seq.mp.liftTree atPair).mp h.first).mp (h.second.spec.spec.mp Seq.top)
  have d := Seq.gen 15 (Seq.gen 16 k.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact LTF.U1.cut (both rankSupply Square.orderedSome) d.intro.proof

def constantRange := all 73 (all 74 (imp (edge 77 73 74) (eq 74 78)))
def loop := conj (mem 77 D) (conj (edge 77 78 78) constantRange)
private def graphPair := conj (mem 123 D) (Lift.ordered 123 78 78)

private def matchPair : Rule (op 16 73 74) (imp (op 16 78 78) (conj (eq 73 78) (eq 74 78))) :=
  by
    have h : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
        (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
      ⟨.generalize 30 (.generalize 31 (.generalize 32
        (.generalize 33 (.generalize 34 Ordered.inject))))⟩
    exact (((((h.inst 16 (by decide +kernel)).inst 73 (by decide +kernel)).inst 74
      (by decide +kernel)).inst 78 (by decide +kernel)).inst 78 (by decide +kernel)).proof

private def output : Seq [singletonAt 123 77,graphPair] constantRange := by
  let Γ := [edge 77 73 74,singletonAt 123 77,graphPair]
  have a : Seq Γ (singletonAt 123 77) := Seq.top.weak
  have b : Seq Γ graphPair := Seq.top.weak.weak
  have v : Seq Γ (imp (Lift.ordered 123 78 78) (op 123 78 78)) :=
    (((Seq.mp.liftTree (.generalize 13 (.generalize 15 (.generalize 16
      Bounds.canonical)))).inst 123 (by decide +kernel)).inst 78 (by decide +kernel)).inst 78 (by decide +kernel)
  have c : Seq Γ (iff (EntryCanon.query 77 73 74) (edge 77 73 74)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 77 (by decide +kernel)).inst 73 (by decide +kernel)).inst 74 (by decide +kernel)
  have d : Seq Γ (eq 74 78) := by
    apply Seq.obtainEx (c.second.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := conj (mem 16 77) (op 16 73 74)::Γ
    have t : Seq Δ (conj (mem 16 77) (op 16 73 74)) := Seq.top
    have e : Seq Γ (iff (mem 16 77) (eq 16 123)) := a.first.inst 16 (by decide +kernel)
    have m := e.first.weak.mp t.first
    have j : Seq Δ (op 16 78 78) := by
      apply Seq.raa (v.mp b.second).weak.weak
      exact eqMove m.weak Seq.top (by decide +kernel)
    exact (((Seq.mp.liftTree matchPair).mp t.second).mp j).second
  exact Seq.gen 73 (Seq.gen 74 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))

private def atLoop : Rule graphPair (imp point (ex 77 loop)) := by
  have k : Seq [point,graphPair] point := Seq.top
  have u : Seq [point,graphPair] graphPair := Seq.top.weak
  have d : Seq [point,graphPair] (ex 77 loop) := by
    apply Seq.obtainEx (k.spec.mp u.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [singletonAt 123 77,point,graphPair]
    have h : Seq Γ (singletonAt 123 77) := Seq.top
    have e : Seq Γ (iff (mem 123 77) (eq 123 123)) := h.first.inst 123 (by decide +kernel)
    have z := Seq.pair (e.second.mp (Seq.ax (.refl 123))) u.second.weak
    have m : Seq Γ (edge 77 78 78) := Alpha.convert (Seq.witness 123 z) (by decide +kernel)
    have f := ((Seq.mp.liftTree output.intro.intro.proof).mp u.weak).mp h
    exact Seq.witness 77 (Seq.pair h.second (Seq.pair m f))
  exact d.intro.intro.proof

def makeLoop : Rule layered (all 78 (imp (mem 78 D) (ex 77 loop))) := by
  let arg := conj point (tests D (ex 123 pair))
  have h : Seq [mem 78 D,arg] arg := Seq.top.weak
  have e : Seq [mem 78 D,arg] (imp (conj (mem 78 D) (mem 78 D)) (ex 123 graphPair)) :=
    (h.second.inst 78 (by decide +kernel)).inst 78 (by decide +kernel)
  have a : Seq [mem 78 D,arg] (ex 77 loop) := by
    apply Seq.obtainEx (e.mp (Seq.pair Seq.top Seq.top)) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact ((Seq.mp.liftTree atLoop).mp Seq.top).mp h.first.weak
  have d := Seq.gen 78 a.intro (fresh (by decide +kernel))
  exact LTF.U1.cut (both (LTF.U1.cut rankSupply (LTF.U1.cut project singles))
    Square.orderedSome) d.intro.proof

end LTF.UG2.Small
