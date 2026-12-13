import LTF.UG3.RankTest

/-! Limit and rank-stage absoluteness at arbitrary internal
parameters. The three specializations leave both cut parameters free. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (Same)
set_option maxRecDepth 8192

private def orderTest := conj (Endpoint.trans 64)
  (conj (all 66 (imp (mem 66 64) (Endpoint.trans 66))) (RankHeight.linear 64))
private def present := ex 33 (mem 33 64)
private def smallLimit := conj orderTest (conj present (Cofinal.unbounded 64))
def cutLimit := OpenB.read (B.EmbeddingFormula.limit (64 : Fin 140))

private def transTest {Γ : List Formula} {x : Nat} (u : Space Γ 200)
    (h : Seq Γ (mem x 200)) (a : Fresh 40 Γ)
    (b : Fresh 41 (mem 40 x::mem 40 200::Γ)) : Same Γ 200 (Endpoint.trans x) := by
  let Δ := mem 40 x::mem 40 200::Γ
  have m : Seq Δ (imp (mem 41 40) (mem 41 200)) := u.weak.weak.down Seq.top.weak
  have t := Relativize.underAll (Relativize.member 200 41 40)
    (Relativize.member 200 41 x) m b
  exact Relativize.underAll (Relativize.member 200 40 x) t (u.down h) a

private def linearTest : Rule (Endpoint.trans 200) (imp (mem 64 200)
    (sameIn 200 (RankHeight.linear 64))) := by
  let Γ := [mem 64 200,Endpoint.trans 200]
  let p := conj (mem 34 64) (mem 35 64)
  let q := imp (neg LimitPair.forward) (mem 35 34)
  have u : Space Γ 200 := room Seq.top.weak
  have t : Seq Γ (mem 64 200) := Seq.top
  have z : Seq Γ (imp p (twoPoints 200 34 35)) := by
    have v : Seq (p::Γ) p := Seq.top
    exact (Seq.pair ((u.down t).weak.mp v.first) ((u.down t).weak.mp v.second)).intro
  have a : Same (mem 35 200::mem 34 200::Γ) 200 p := Relativize.same _
  have b : Same (p::mem 35 200::mem 34 200::Γ) 200 q := Relativize.same _
  exact (allBoth z a b (fresh (by decide)) (fresh (by decide))).intro.intro.proof

private def order : Rule (Endpoint.trans 200) (imp (mem 64 200)
    (sameIn 200 orderTest)) := by
  let Γ := [mem 64 200,Endpoint.trans 200]
  have h : Seq Γ (Endpoint.trans 200) := Seq.top.weak
  have v : Seq Γ (mem 64 200) := Seq.top
  have u := room h
  have a := transTest u v (fresh (by decide)) (fresh (by decide))
  let Δ := mem 66 64::mem 66 200::Γ
  have w : Seq Δ (mem 66 200) := Seq.top.weak
  have r := transTest u.weak.weak w (fresh (by decide)) (fresh (by decide))
  have b := Relativize.underAll (Relativize.member 200 66 64) r (u.down v) (fresh (by decide))
  have c := ((Seq.mp.liftTree linearTest).mp h).mp v
  have t : Same Γ 200 orderTest := Relativize.both a (Relativize.both b.weak c.weak.weak)
  exact t.intro.intro.proof

private def limitTest : Rule (Endpoint.trans 200) (imp (mem 64 200)
    (sameIn 200 smallLimit)) := by
  let Γ := [mem 64 200,Endpoint.trans 200]
  have h : Seq Γ (Endpoint.trans 200) := Seq.top.weak
  have v : Seq Γ (mem 64 200) := Seq.top
  have u := room h
  have t := ((Seq.mp.liftTree order).mp h).mp v
  have a : Seq Γ (imp (mem 33 64) (mem 33 200)) := u.down v
  have b : Seq Γ (imp (mem 34 64) (mem 34 200)) := u.down v
  have p : Same Γ 200 present := Relativize.existential (Relativize.member 200 33 64)
    (Relativize.findsWhen _ a (fresh (by decide))) (fresh (by decide))
  let q := conj (mem 34 64) (mem 33 34)
  have z : Seq Γ (imp q (mem 34 200)) := by
    have m : Seq (q::Γ) q := Seq.top
    exact (b.weak.mp m.first).intro
  have d : Same Γ 200 (ex 34 q) :=
    Relativize.underEx (Relativize.member 200 34 64) (Relativize.member 200 33 34)
      z (fresh (by decide))
  have e : Same Γ 200 (Cofinal.unbounded 64) :=
    Relativize.underAll (Relativize.member 200 33 64) d.weak.weak a (fresh (by decide))
  have s : Same Γ 200 smallLimit := Relativize.both t (Relativize.both p.weak e.weak.weak)
  exact s.intro.intro.proof

def readLimit : Rule (Endpoint.trans 200) (imp (mem 64 200)
    (sameIn 200 cutLimit)) := by
  let Γ := [mem 64 200,Endpoint.trans 200]
  have h : Seq Γ (sameIn 200 smallLimit) :=
    ((Seq.mp.liftTree limitTest).mp Seq.top.weak).mp Seq.top
  have s : Rule (sameIn 200 smallLimit) (sameIn 200 cutLimit) := Alpha.sound 120 _ _ (by decide)
  exact ((Seq.mp.liftTree s).mp h).intro.intro.proof

end LTF.UG3.Inward.Ranks

namespace LTF.UG3.Inward
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
set_option maxRecDepth 8192

def levelTest (u : RankInputs) : Rule Ranks.outer (imp (mem 64 200) (imp (mem 68 200)
    (sameIn 200 (Narrow.level 64 68)))) := by
  let Γ := [mem 68 200,mem 64 200,Ranks.outer]
  have h : Seq Γ Ranks.outer := Seq.top.weak.weak
  have m : Seq Γ (imp Ranks.outer (Endpoint.trans 200)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 201
      (by decide)).inst 200 (by decide)
  have a := ((Seq.mp.liftTree Ranks.readLimit).mp (m.mp h)).mp Seq.top.weak
  have b := (((Seq.mp.liftTree (Ranks.rankTest u)).mp h).mp Seq.top.weak).mp Seq.top
  exact (Relativize.both a b.weak).intro.intro.intro.proof

def levelTestsAt (r i : Nat) := imp (((conj OpenB.low OpenB.domainStage).change 1 i).change 3 r)
  (imp (mem 64 r) (imp (mem 68 r) (sameIn r (Narrow.level 64 68))))

def levelD (u : RankInputs) : Tree (levelTestsAt 30 27) := by
  have d := Seq.mp.liftTree (Δ:=[]) (.generalize 200 (.generalize 201 (levelTest u)))
  exact ((d.inst 30 (by decide)).inst 27 (by decide)).proof

def levelEta (u : RankInputs) : Tree (levelTestsAt 91 90) := by
  have d := Seq.mp.liftTree (Δ:=[]) (.generalize 200 (.generalize 201 (levelTest u)))
  exact ((d.inst 91 (by decide)).inst 90 (by decide)).proof

def levelTop (u : RankInputs) : Tree (levelTestsAt 107 106) := by
  have d := Seq.mp.liftTree (Δ:=[]) (.generalize 200 (.generalize 201 (levelTest u)))
  exact ((d.inst 107 (by decide)).inst 106 (by decide)).proof

end LTF.UG3.Inward
