import LTF.UG4.Slice
import LTF.U1.Adjunction

/-! G41c. Retain the original hierarchy on a transitive initial
domain. Both implications of the rank equation survive the restriction. -/
namespace LTF.UG4.RankRow
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Prefix (fresh)
open RankRule (H sub)
set_option maxRecDepth 8192

def agrees := Truncated.agrees.change 52 H
def defn := Truncated.definition.change 52 H
def item (f : Nat) := conj (mem 2 1) (conj (query f 2 13) (sub 15 13))
def lower (f : Nat) := ex 2 (ex 13 (item f))
def legal := conj (transitive 51) (conj Truncated.clean (conj agrees RankBridge.raw))

private def domain : Rule Truncated.clean (imp (query 53 1 3) (mem 1 51)) := by
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  let Γ := [query 53 1 3,Truncated.clean]
  let p := conj (mem 16 53) (op 16 1 3)
  have a : Seq Γ (imp (op 16 37 38) (imp (op 16 1 3) (conj (eq 37 1) (eq 38 3)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide)).inst 37 (by decide)).inst 38
      (by decide)).inst 1 (by decide)).inst 3 (by decide)
  have h : Seq Γ Truncated.clean := Seq.top.weak
  have c : Seq Γ (imp (mem 16 53) (Truncated.keep 16)) := h.inst 16 (by decide)
  have u : Seq (p::Γ) p := Seq.top
  have v : Seq (Truncated.coordinate 16::p::Γ) (Truncated.coordinate 16) := Seq.top
  have e := (a.weak.weak.mp v.second).mp u.second.weak
  have z : Seq (Truncated.coordinate 16::p::Γ) (mem 1 51) := eqMove e.first v.first (by decide)
  have y := (Height.unpack [37,38] z (by decide)).intro.mp (c.weak.mp u.first)
  exact (Seq.obtainEx (Seq.top : Seq Γ (query 53 1 3)) y (fresh (by decide)) (by decide)).intro.intro.proof

private def ctx := [query 53 1 3,legal]
private def member : Seq ctx (mem 1 51) := by
  have h : Seq ctx legal := Seq.top.weak
  exact ((Seq.mp.liftTree domain).mp h.second.first).mp Seq.top

private def atLower : Seq ctx (imp (mem 2 1) (iff (query 53 2 13) (query H 2 13))) := by
  have h : Seq ctx legal := Seq.top.weak
  have m := (h.first.spec.mp member).spec
  have f : Seq ctx (imp (mem 2 51) (all 38 (iff (query 53 2 38) (query H 2 38)))) :=
    h.second.second.first.inst 2 (by decide)
  have g : Seq (mem 2 1::ctx) (iff (query 53 2 13) (query H 2 13)) :=
    (f.weak.mp (m.weak.mp Seq.top)).inst 13 (by decide)
  exact g.intro

private def rank : Rule legal (Endpoint.rule 53) := by
  have h : Seq ctx legal := Seq.top.weak
  have f : Seq ctx (imp (mem 1 51) (all 38 (iff (query 53 1 38) (query H 1 38)))) :=
    h.second.second.first.inst 1 (by decide)
  have g : Seq ctx (iff (query 53 1 3) (query H 1 3)) := (f.mp member).inst 3 (by decide)
  have r : Seq ctx (iff (mem 15 3) (lower H)) :=
    (h.second.second.second.spec.spec.mp (g.first.mp Seq.top)).spec
  have a : Seq (item H::ctx) (item H) := Seq.top
  have b : Seq (item 53::ctx) (item 53) := Seq.top
  have i : Seq (item H::ctx) (item 53) := Seq.pair a.first
    (Seq.pair ((atLower.weak.mp a.first).second.mp a.second.first) a.second.second)
  have j : Seq (item 53::ctx) (item H) := Seq.pair b.first
    (Seq.pair ((atLower.weak.mp b.first).first.mp b.second.first) b.second.second)
  have u := (Height.unpack [2,13] (Seq.witness 2 (Seq.witness 13 i)) (by decide)).intro
  have v := (Height.unpack [2,13] (Seq.witness 2 (Seq.witness 13 j)) (by decide)).intro
  have d : Seq ctx (iff (mem 15 3) (lower 53)) := Seq.pair
    (Seq.intro (u.weak.mp (r.first.weak.mp Seq.top)))
    (Seq.intro (r.second.weak.mp (v.weak.mp Seq.top)))
  have l := Seq.gen 15 d (fresh (by decide))
  exact (Seq.gen 1 (Seq.gen 3 l.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def data := conj (transitive 51) (conj (Coordinate.total H 51)
  (conj (query H 128 31) RankBridge.raw))
def need := conj (succAt 128 51) data
def output := conj (succAt 128 51) (conj (conj Truncated.clean (Coordinate.total 53 51))
  (conj (query 53 128 31) (Endpoint.rule 53)))
def stage := OpenB.read (B.EmbeddingFormula.rankStage (128 : Fin 140) 31)
private def readStage : Rule (ex 51 (ex 53 output)) stage := Alpha.sound 128 _ _ (by decide +kernel)

private def actual : Rule need (ex 53 output) := by
  let Γ := [defn,need]
  have h : Seq Γ need := Seq.top.weak
  have d : Seq Γ defn := Seq.top
  have c : Seq Γ Truncated.clean := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have a : Seq Γ (iff (mem 36 53) (conj (mem 36 H) (Truncated.keep 36))) := d.inst 36 (by decide)
    exact (a.first.weak.mp Seq.top).second
  have u : Seq Γ (imp defn agrees) :=
    (Seq.mp.liftTree (Tree.generalize 52 Truncated.lookup)).inst H (by decide)
  have k : Seq Γ (imp agrees (imp (Coordinate.total H 51) (Coordinate.total 53 51))) :=
    (Seq.mp.liftTree (Tree.generalize 52 TruncatedMap.preserves)).inst H (by decide)
  have a := u.mp d
  have t := (k.mp a).mp h.second.second.first
  have p : Seq Γ (iff (mem 128 51) (imp (neg (mem 128 128)) (eq 128 128))) :=
    h.first.inst 128 (by decide)
  have i := p.second.mp (Seq.intro (Seq.ax (.refl 128)))
  have v : Seq Γ (imp (mem 128 51) (all 38 (iff (query 53 128 38) (query H 128 38)))) :=
    a.inst 128 (by decide)
  have w : Seq Γ (iff (query 53 128 31) (query H 128 31)) := (v.mp i).inst 31 (by decide)
  have b := h.second.second.second
  have l := (Seq.mp.liftTree rank).mp (Seq.pair h.second.first (Seq.pair c (Seq.pair a b.second)))
  have y : Seq Γ output := Seq.pair h.first (Seq.pair (Seq.pair c t)
    (Seq.pair (w.second.mp b.first) l))
  have e : Seq [need] (ex 53 defn) :=
    (Seq.mp.liftTree (Tree.generalize 52 Truncated.separate)).inst H (by decide)
  exact (Seq.obtainEx e (Seq.witness 53 y) (fresh (by decide)) (by decide)).intro.proof

private def successor : Tree (ex 51 (succAt 128 51)) := by
  have d : Seq [] (ex 65 (Junk.add 128 128 65)) :=
    ((Seq.mp.liftTree Junk.adjoin).inst 128 (by decide)).inst 128 (by decide)
  have e : Seq [] (ex 51 (Junk.add 128 128 51)) := Alpha.convert d (by decide)
  let Γ := [Junk.add 128 128 51]
  have h : Seq Γ (Junk.add 128 128 51) := Seq.top
  let p := imp (neg (mem 67 128)) (eq 67 128)
  have t : Seq [neg (mem 67 51),p,Junk.add 128 128 51] (neg (mem 67 51)) := Seq.top
  have n := Seq.deny (h.second.spec.first.weak.weak.weak.mp Seq.top) t.weak
  have k : Seq [p,Junk.add 128 128 51] p := Seq.top
  have z := k.weak.mp n
  have b : Seq [neg (mem 67 51),p,Junk.add 128 128 51] (neg (mem 128 51)) :=
    eqMove z t (by decide)
  have f := Seq.gen 67 (Seq.pair h.second.spec.second (Seq.raa h.first.weak.weak b).intro)
    (fresh (by decide))
  have g : Seq Γ (succAt 128 51) := Alpha.convert f (by decide)
  have y : Seq [] (ex 51 (succAt 128 51)) := Seq.obtainEx e (Seq.witness 51 g)
    (by simp [Fresh]) (by decide)
  exact y.proof

def input := conj (transitive 27) (conj (transitive 128) (conj (mem 128 27)
  (conj (Coordinate.total H 27) (conj (query H 128 31) RankBridge.raw))))

def derive : Rule input stage := by
  let Γ := [succAt 128 51,input]
  have h : Seq Γ input := Seq.top.weak
  have s : Seq Γ (succAt 128 51) := Seq.top
  have a : Seq Γ (imp (transitive 128) (imp (succAt 128 51)
      (conj (transitive 51) (mem 128 51)))) :=
    ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer))).inst
      128 (by decide)).inst 51 (by decide)
  have t := ((a.mp h.second.first).mp s).first
  have g := h.second.second
  have b : Seq Γ (imp (mem 128 27) (all 2 (imp (mem 2 128) (mem 2 27)))) :=
    h.first.inst 128 (by decide)
  have c : Seq Γ (imp (mem 36 128) (mem 36 27)) := (b.mp g.first).inst 36 (by decide)
  have p : Seq Γ (iff (mem 36 51) (imp (neg (mem 36 128)) (eq 36 128))) :=
    s.inst 36 (by decide)
  have i : Seq (mem 36 51::Γ) (mem 36 27) := by
    have n : Seq (neg (mem 36 27)::mem 36 51::Γ) (neg (mem 36 128)) :=
      Seq.deny (c.weak.weak.weak.mp Seq.top) Seq.top.weak
    have e := (p.first.weak.mp Seq.top).weak.mp n
    have z : Seq (neg (mem 36 27)::mem 36 51::Γ) (neg (mem 128 27)) :=
      eqMove e Seq.top (by decide)
    exact Seq.raa g.first.weak.weak z
  have k := Seq.gen 36 (Seq.intro (g.second.first.spec.weak.mp i)) (fresh (by decide))
  have y : Seq Γ need := Seq.pair s (Seq.pair t (Seq.pair k g.second.second))
  have d := (Seq.mp.liftTree actual).mp y
  have z : Seq [input] (ex 51 (ex 53 output)) := Seq.obtainEx (Seq.mp.liftTree successor)
    (Seq.witness 51 d) (fresh (by decide)) (by decide)
  exact ((Seq.mp.liftTree readStage).mp z).intro.proof

end LTF.UG4.RankRow


/-! G41d. Apply the top rank equation to a doubleton. The resulting
earlier level contains both arguments and itself belongs to the top. -/
namespace LTF.UG4.Pick
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (powers system)
open LTF.C.Hilbert.Formula
open Prefix (fresh)
open EntryCanon (query)
open RankRule (H sub)
set_option maxRecDepth 8192

def graph := ((RankCut.graph H).change 1 27).change 3 30
def lowerLimit := conj (transitive 27) (LimitPair.limit.change 30 27)
def input := conj lowerLimit graph
def select := ex 31 (ex 128 Common.picked)
def both := conj (mem 14 30) (mem 16 30)
def packed := conj (Restriction.unordered 38 14 16 42) (mem 38 30)
def coordinates := RankPair.earlier 27 38 128 31

private def nodes : Rule Prefix.levelPremise (ex H graph) := by
  have t : Rule (conj (RankCut.graph H) RankCut.levels) (RankCut.graph H) := U1.project
  let h := U1.cut RankCut.derive (Stage.liftEx H t)
  have d : Seq [] (imp Prefix.levelPremise (ex H graph)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 h))).inst 27 (by decide)).inst 30 (by decide)
  exact d.proof

private def low : Rule Prefix.levelPremise lowerLimit := by
  have h : Seq [Prefix.levelPremise] Prefix.levelPremise := Seq.top
  have f : Seq [Prefix.levelPremise] (transitive 27) := Alpha.convert h.first.first.first (by decide)
  have d : Seq [Prefix.levelPremise] (LimitPair.down.change 30 27) :=
    Alpha.convert h.first.first.second.first (by decide)
  have s : Seq [Prefix.levelPremise] (LimitPair.linear.change 30 27) :=
    Alpha.convert h.first.first.second.second (by decide)
  have t : Seq [Prefix.levelPremise] (LimitPair.step.change 30 27) :=
    Alpha.convert h.first.second.second (by decide)
  exact (Seq.pair f (Seq.pair d (Seq.pair s t))).intro.proof

private def doubleton : Rule input (imp both (ex 38 packed)) := by
  have h : Seq [input] input := Seq.top
  have d : Seq [input] (imp (LimitPair.limit.change 30 27) (RankPair.directed.change 30 27)) :=
    (Seq.mp.liftTree (Tree.generalize 30 LimitPair.derive)).inst 27 (by decide)
  have a := h.second.first
  have f : Seq [input] ((RankPair.input.change 30 27).change 31 30) :=
    Seq.pair a.first (Seq.pair a.second.first (Seq.pair a.second.second (d.mp h.first.second)))
  have r : Seq [input] (imp ((RankPair.input.change 30 27).change 31 30)
      (RankPair.result.change 31 30)) :=
    ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 RankPair.derive))).inst
      27 (by decide)).inst 30 (by decide)
  have b : Seq [input] (all 14 (all 16 (imp both (ex 38 packed)))) :=
    Alpha.convert (r.mp f) (by decide)
  exact b.spec.spec.intro.proof

private def topRule : Rule input (RankPair.rule 27 30) := by
  have h : Seq [input] input := Seq.top
  have a := h.second.first
  have d : Seq [input] (imp (query H 27 30) (RankPair.rule 27 30)) :=
    (a.first.inst 27 (by decide)).inst 30 (by decide)
  exact (d.mp a.second.first).intro.proof

private def ctx := [coordinates,packed,input]
private def member : Seq ctx (mem 31 30) := by
  have h : Seq ctx coordinates := Seq.top
  have t : Seq ctx (iff (mem 31 30) (RankPair.test 27 31)) :=
    ((Seq.mp.liftTree topRule).mp (Seq.top.weak.weak : Seq ctx input)).inst 31 (by decide)
  have s : Seq ctx (sub 31 31) :=
    Seq.mp.liftTree (Tree.generalize 16 (Seq.self (Γ:=[]) (mem 16 31)).proof)
  have a : Seq ctx (RankPair.earlier 27 31 128 31) := Seq.pair h.first (Seq.pair h.second.first s)
  have q : Seq ctx (ex 13 (RankPair.earlier 27 31 128 13)) := by
    let n := all 13 (neg (RankPair.earlier 27 31 128 13))
    have k : Seq (n::ctx) n := Seq.top
    exact Seq.deny a.weak (k.inst 31 (by decide))
  have v : Seq ctx (RankPair.test 27 31) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 27 31 2 13)))
    have k : Seq (n::ctx) n := Seq.top
    exact Seq.deny q.weak (k.inst 128 (by decide))
  exact t.second.mp v

private def contain : Seq ctx (conj (mem 14 31) (mem 16 31)) := by
  have h : Seq ctx coordinates := Seq.top
  have p : Seq ctx packed := Seq.top.weak
  have a : Seq ctx (iff (mem 14 38) (imp (neg (eq 14 14)) (eq 14 16))) :=
    p.first.inst 14 (by decide)
  have b : Seq ctx (iff (mem 16 38) (imp (neg (eq 16 14)) (eq 16 16))) :=
    p.first.inst 16 (by decide)
  have x := a.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 14)) Seq.top))
  have y := b.second.mp (Seq.intro (Seq.ax (.refl 16)))
  have r : Seq ctx (imp (mem 14 38) (mem 14 31)) := h.second.second.inst 14 (by decide)
  exact Seq.pair (r.mp x) (h.second.second.spec.mp y)

private def choose : Seq ctx select := by
  have h : Seq ctx input := Seq.top.weak.weak
  have p : Seq ctx coordinates := Seq.top
  have t : Seq ctx (imp (mem 128 27) (Endpoint.trans 128)) := h.first.second.first.inst 128 (by decide)
  have u : Seq ctx (transitive 128) := Alpha.convert (t.mp p.first) (by decide)
  have v : Seq ctx RankRow.input := Seq.pair h.first.first (Seq.pair u (Seq.pair p.first
    (Seq.pair h.second.second (Seq.pair p.second.first h.second.first.first))))
  have l := Seq.pair p.first ((Seq.mp.liftTree RankRow.derive).mp v)
  exact Seq.witness 31 (Seq.witness 128 (Seq.pair l (Seq.pair member contain)))

private def fromPair : Rule input (imp packed select) := by
  let Γ := [packed,input]
  have h : Seq Γ input := Seq.top.weak
  have a : Seq Γ packed := Seq.top
  have t : Seq Γ (iff (mem 38 30) (RankPair.test 27 38)) :=
    ((Seq.mp.liftTree topRule).mp h).inst 38 (by decide)
  have p : Seq Γ (ex 128 (ex 31 coordinates)) := Alpha.convert (t.first.mp a.second) (by decide)
  exact ((Height.unpack [128,31] choose (by decide +kernel)).intro.mp p).intro.intro.proof

private def combine : Rule input Common.pick := by
  have h : Seq [input] input := Seq.top
  have a := (Seq.mp.liftTree doubleton).mp h
  have b := (Seq.mp.liftTree fromPair).mp h
  have v : Seq [both,input] select := Seq.obtainEx (a.weak.mp Seq.top)
    (b.weak.weak.mp Seq.top) (fresh (by decide)) (by decide +kernel)
  exact (Seq.gen 14 (Seq.gen 16 v.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def derive : Rule powers Common.pick := by
  have h : Seq [powers] Prefix.levelPremise := ⟨Slice.premise⟩
  have z : Seq [graph,lowerLimit] input := Seq.pair Seq.top.weak Seq.top
  have q := (Seq.mp.liftTree combine).mp z
  have t := (Height.unpack [H] q (by decide +kernel)).intro.intro.proof
  have v := (Seq.mp.liftTree low).mp h
  have r := (Seq.mp.liftTree nodes).mp h
  exact (((Seq.mp.liftTree t).mp v).mp r).intro.proof

end LTF.UG4.Pick

namespace LTF.UG4
open LTF.C.Hilbert LTF.U1 LTF.U1.Geometry

def common : Rule system Diagonal.common := Common.assemble Pick.derive Slice.derive

end LTF.UG4
