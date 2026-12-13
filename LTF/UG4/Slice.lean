import LTF.UG4.Common

/-! G41b. Separate the square of an arbitrary trace. Keep the same
ordered-pair witness when recovering its two coordinates. -/
namespace LTF.UG4.Slice
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (powers piece carrierData)
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)
open Ordered (op)
open Prefix (fresh canon)
set_option maxRecDepth 8192

def box (i j d : Nat) := conj (mem i d) (mem j d)
def coords (w : Nat) := conj (box 37 38 30) (conj (box 37 38 31) (op w 37 38))
def keep (w : Nat) := ex 37 (ex 38 (coords w))
def spec := all 0 (iff (mem 0 32) (conj (mem 0 13) (keep 0)))

private def separate : Tree (ex 32 spec) := by
  let p := keep 0
  let s := all p.domain (ex p.subset p.defining)
  have a : Seq [] s := ⟨Tree.omitBind s s.bound (.leaf (.separation p))⟩
  have h : Seq [] (ex p.subset (all 0 (iff (mem 0 p.subset) (conj (mem 0 13) (keep 0))))) :=
    a.inst 13 (by decide)
  exact (Alpha.convert h (q := ex 32 spec) (by decide)).proof

private def rest := conj (Restriction.unordered 9 37 38 11) (Restriction.unordered 0 8 9 12)
private def double := Restriction.unordered 8 37 37 10
private def singletonRule : Rule double (singleton 8 37 10) := by
  have h : Seq [double] double := Seq.top
  have t : Seq [mem 10 8,double] (imp (neg (eq 10 37)) (eq 10 37)) :=
    h.spec.first.weak.mp Seq.top
  have a : Seq [mem 10 8,double] (eq 10 37) := Seq.raa (t.weak.mp Seq.top) Seq.top
  have b : Seq [eq 10 37,double] (mem 10 8) :=
    h.spec.second.weak.mp (Seq.intro Seq.top.weak)
  exact (Seq.gen 10 (Seq.pair a.intro b.intro) (fresh (by decide))).intro.proof

private def pair : Rule (op 0 37 38) (Lift.ordered 0 37 38) := by
  let q := conj double rest
  have h : Seq [op 0 37 38] (op 0 37 38) := Seq.top
  have t : Seq [op 0 37 38] (ex 8 (ex 9 q)) := Alpha.convert h (by decide)
  have b : Seq [q,op 0 37 38] q := Seq.top
  have c := Seq.witness 8 (Seq.pair ((Seq.mp.liftTree singletonRule).mp b.first)
    (Seq.witness 9 b.second))
  exact ((Height.unpack [8,9] c (by decide)).intro.mp t).intro.proof

private def clean : Rule spec (Height.clean 32) := by
  let Γ := [mem 0 32,spec]
  have h : Seq Γ spec := Seq.top.weak
  have a : Seq (coords 0::Γ) (coords 0) := Seq.top
  have b := Seq.witness 37 (Seq.witness 38
    (Seq.pair a.first ((Seq.mp.liftTree pair).mp a.second.second)))
  have c : Seq Γ Height.cut := Alpha.convert
    ((Height.unpack [37,38] b (by decide)).intro.mp (h.spec.first.mp Seq.top).second) (by decide)
  exact (Seq.gen 0 c.intro (fresh (by decide))).intro.proof

private def found := conj (mem 16 32) (op 16 39 40)
private def eligible : Rule spec (imp found (box 39 40 31)) := by
  let Γ := [found,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ found := Seq.top
  have d : Seq Γ (iff (mem 16 32) (conj (mem 16 13) (keep 16))) := h.inst 16 (by decide)
  let u := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have i : Seq Γ (imp (op 16 37 38) (imp (op 16 39 40) (conj (eq 37 39) (eq 38 40)))) :=
    (((((Seq.mp.liftTree u).inst 16 (by decide)).inst 37 (by decide)).inst 38
      (by decide)).inst 39 (by decide)).inst 40 (by decide)
  have g : Seq (coords 16::Γ) (coords 16) := Seq.top
  have e := (i.weak.mp g.second.second).mp t.second.weak
  have b : Seq (coords 16::Γ) (box 39 40 31) :=
    Seq.pair (eqMove e.first g.second.first.first (by decide))
      (eqMove e.second g.second.first.second (by decide))
  exact ((Height.unpack [37,38] b (by decide)).intro.mp
    (d.first.mp t.first).second).intro.intro.proof

private def cells : Rule spec (Height.tests 30 (iff (Height.cell 32)
    (conj (Height.inSquare 31) (Height.cell 13)))) := by
  let Γ := [box 39 40 30,spec]
  have h : Seq Γ spec := Seq.top.weak
  have t : Seq Γ (box 39 40 30) := Seq.top
  have a : Seq Γ (iff (query 32 39 40) (edge 32 39 40)) :=
    (((Seq.mp.liftTree canon).inst 32 (by decide)).inst 39 (by decide)).inst 40 (by decide)
  have b : Seq Γ (iff (query 13 39 40) (edge 13 39 40)) :=
    (((Seq.mp.liftTree canon).inst 13 (by decide)).inst 39 (by decide)).inst 40 (by decide)
  have m : Seq Γ (iff (mem 16 32) (conj (mem 16 13) (keep 16))) := h.inst 16 (by decide)
  let rhs := conj (box 39 40 31) (edge 13 39 40)
  have p : Seq (found::Γ) found := Seq.top
  have u := ((Seq.mp.liftTree eligible).mp h.weak).mp p
  have v := Seq.witness 16 (Seq.pair (m.first.weak.mp p.first).first p.second)
  have f : Seq Γ (imp (edge 32 39 40) rhs) :=
    Seq.intro ((Height.unpack [16] (Seq.pair u (b.first.weak.mp v))
      (by decide)).intro.weak.mp (a.second.weak.mp Seq.top))
  let z := conj (mem 16 13) (op 16 39 40)
  let Δ := z::rhs::Γ
  have j : Seq Δ z := Seq.top
  have r : Seq Δ rhs := Seq.top.weak
  have y : Seq Δ (keep 16) :=
    Alpha.convert (Seq.witness 39 (Seq.witness 40
      (Seq.pair t.weak.weak (Seq.pair r.first j.second)))) (by decide)
  have q := a.first.weak.weak.mp
    (Seq.witness 16 (Seq.pair (m.second.weak.weak.mp (Seq.pair j.first y)) j.second))
  have rev : Seq (rhs::Γ) (edge 32 39 40) :=
    (Height.unpack [16] q (by decide)).intro.mp (b.second.weak.mp Seq.top.second)
  have g := Seq.gen 39 (Seq.gen 40 (Seq.pair f rev.intro).intro (fresh (by decide))) (fresh (by decide))
  have k : Seq [spec] (Height.tests 30 (iff (Height.cell 32)
      (conj (Height.inSquare 31) (Height.cell 13)))) := Alpha.convert g (by decide)
  exact k.intro.proof

def closure := conj (RankPower.exactPower.change 31 30) (LevelSubset.result.change 31 30)
def premise : Rule powers Prefix.levelPremise := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  have d := c.first.first.first.first.second
  have a : Seq [powers] (OpenB.low.change 1 27) := Alpha.convert d.first.first (by decide)
  have b : Seq [powers] ((OpenB.domainStage.change 1 27).change 3 30) :=
    (Seq.mp.liftTree (Alpha.sound 72 _ _ (by decide +kernel))).mp d.second.first
  exact (Seq.pair a b).intro.proof

def closedLevel : Rule Prefix.levelPremise closure := by
  let p := conj OpenB.low OpenB.domainStage
  have h : Seq [p] (InternalCut.conclusion 3) := ⟨InternalCut.domain⟩
  have d : Seq [p] (FixedCut.facts 1 3) := ⟨FixedCut.domain⟩
  let t := Tree.generalize 1 (Tree.generalize 3 (Seq.pair h.first d.second.first).intro.proof)
  have z : Seq [] (imp Prefix.levelPremise closure) :=
    ((Seq.mp.liftTree t).inst 27 (by decide)).inst 30 (by decide)
  exact z.proof

open PairEnvelope (cover)
def caps := conj (cover 31 61) (cover 61 62)
private def bound : Rule caps (imp spec (all 34 (imp (mem 34 32) (mem 34 62)))) := by
  let Γ := [mem 34 32,spec,caps]
  have d : Seq Γ spec := Seq.top.weak
  have h : Seq Γ caps := Seq.top.weak.weak
  have t : Seq Γ (iff (mem 34 32) (conj (mem 34 13) (keep 34))) := d.inst 34 (by decide)
  have r : Seq Γ (imp caps (imp (box 37 38 31) (imp (op 34 37 38) (mem 34 62)))) :=
    (Seq.mp.liftTree (Tree.generalize 60 PairEnvelope.boundPair)).inst 31 (by decide)
  have a : Seq (coords 34::Γ) (coords 34) := Seq.top
  have b := ((r.mp h).weak.mp a.second.first).mp a.second.second
  have x := (Height.unpack [37,38] b (by decide)).intro.mp (t.first.mp Seq.top).second
  exact (Seq.gen 34 x.intro (fresh (by decide))).intro.intro.proof

def first := conj (mem 61 30) (cover 31 61)
def second := conj (mem 62 30) (cover 61 62)
private def small : Rule closure (imp (mem 31 30) (imp spec (mem 32 30))) := by
  let Γ := [spec,mem 31 30,closure]
  have h : Seq Γ closure := Seq.top.weak.weak
  have p : Seq Γ (all 60 (imp (mem 60 30) (ex 62 (conj (mem 62 30)
      (RankPower.isPower))))) := h.first
  have k : Seq Γ (all 60 (imp (mem 60 30) (ex 62 (conj (mem 62 30) (cover 60 62))))) := by
    apply Seq.gen 60 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.obtainEx (p.spec.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    let Δ := [conj (mem 62 30) RankPower.isPower,mem 60 30,spec,mem 31 30,closure]
    have y : Seq Δ (conj (mem 62 30) RankPower.isPower) := Seq.top
    exact Seq.witness 62 (Seq.pair y.first (Seq.gen 55 y.second.spec.second (fresh (by decide))))
  have f : Seq Γ (imp (mem 31 30) (ex 61 first)) := Alpha.convert (k.inst 31 (by decide)) (by decide)
  have g : Seq Γ (imp (mem 61 30) (ex 62 second)) := k.inst 61 (by decide)
  have x : Seq Γ (imp (mem 62 30) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 30)))) := h.second.inst 62 (by decide)
  have z : Seq Γ (mem 32 30) := by
    apply Seq.obtainEx (f.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    have a : Seq (first::Γ) first := Seq.top
    apply Seq.obtainEx (g.weak.mp a.first) _ (fresh (by decide)) (by decide)
    have b : Seq (second::first::Γ) second := Seq.top
    have v := ((Seq.mp.liftTree bound).mp (Seq.pair a.second.weak b.second)).mp Seq.top.weak.weak
    have r : Seq (second::first::Γ) (imp (all 34 (imp (mem 34 32) (mem 34 62))) (mem 32 30)) :=
      (x.weak.weak.mp b.first).inst 32 (by decide)
    exact r.mp v
  exact z.intro.intro.intro.proof

private def cutGraph : Rule closure Common.slice := by
  let Γ := [mem 31 30,closure]
  have h : Seq Γ closure := Seq.top.weak
  have k := ((Seq.mp.liftTree small).mp h).mp Seq.top
  have a : Seq (spec::Γ) spec := Seq.top
  have p : Seq (spec::Γ) (piece 13 31 32) :=
    Seq.pair ((Seq.mp.liftTree clean).mp a) ((Seq.mp.liftTree cells).mp a)
  have d : Seq Γ (ex 32 Common.small) := Seq.obtainEx (Seq.mp.liftTree separate)
    (Seq.witness 32 (Seq.pair p (k.weak.mp a))) (fresh (by decide)) (by decide)
  exact (Seq.gen 13 (Seq.gen 31 d.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def derive : Rule powers Common.slice := cut premise (cut closedLevel cutGraph)

end LTF.UG4.Slice
