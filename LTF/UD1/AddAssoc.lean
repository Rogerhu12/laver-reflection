import LTF.UD1.AddPath

/-! Read both sides of the associative law from the same two
accumulators. Uniqueness identifies the intermediate and final outputs
with the ones in the supplied graphs. -/
set_option maxRecDepth 8192

namespace LTF.UD1.AddAssoc
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Iteration (N fresh)
open Radix (add)
open GraphStep (castSeq)
open AddOutput (check outputs)

def known := conj (add 140 141 143) (add 141 142 144)
private def assumptions := conj outputs known
private def linkedValues := ex 147 (conj (add 140 144 147) (add 143 142 147))

private def startAt : Rule assumptions start := by
  have h : Seq [assumptions] assumptions := Seq.top
  have p : Seq [assumptions] (check 140 141 143 143) :=
    castSeq ((((h.first.inst 140 (by decide +kernel)).inst 141 (by decide +kernel)).inst 143
      (by decide +kernel)).inst 143 (by decide +kernel)) (by decide +kernel)
  have a : Seq [assumptions] (N 141) := Alpha.convert h.second.first.second.first (by decide +kernel)
  exact (Seq.pair a (Seq.pair (p.mp h.second.first).first h.second.first)).intro.proof

private def reached : Rule assumptions (path 142) := by
  let H := assumptions
  have h : Seq [H] H := Seq.top
  have r := (Seq.mp.liftTree startAt).mp h
  have n : Seq [H] (N 142) := Alpha.convert h.second.second.second.first (by decide +kernel)
  have p := (Seq.mp.liftTree linked).mp r
  have d : Seq [H] (imp (N 142) (path 142)) :=
    castSeq (p.inst 142 (by decide +kernel)) (by decide +kernel)
  exact (d.mp n).intro.proof

private def matchMiddle : Rule assumptions (imp (path 142) linkedValues) := by
  let Γ := [line 142 146 147,assumptions]
  have h : Seq Γ assumptions := Seq.top.weak
  have u : Seq Γ (line 142 146 147) := Seq.top
  have c : Seq Γ (check 141 142 146 144) :=
    castSeq ((((h.first.inst 141 (by decide +kernel)).inst 142 (by decide +kernel)).inst 146
      (by decide +kernel)).inst 144 (by decide +kernel)) (by decide +kernel)
  have e := (c.mp u.second.second.first).second.mp h.second.second
  have p : Seq Γ (add 140 144 147) :=
    castSeq (eqMove e u.second.second.second.first (by decide +kernel)) (by decide +kernel)
  have a := Seq.witness 147 (Seq.pair p u.second.second.second.second)
  have v := OpenB.hide 147 a (fresh (by decide +kernel)) (by decide +kernel)
  exact (OpenB.hide 146 v (fresh (by decide +kernel)) (by decide +kernel)).intro.intro.proof

def lawsAt := addLaw
private def context := [known,lawsAt]
private def unique : Seq context outputs := by
  have h : Seq context lawsAt := Seq.top.weak
  exact (Seq.mp.liftTree AddOutput.derive).mp h

private def together : Seq context linkedValues := by
  have h : Seq context assumptions := Seq.pair unique Seq.top
  have p := (Seq.mp.liftTree reached).mp h
  exact ((Seq.mp.liftTree matchMiddle).mp h).mp p

private def close {p q : Formula} (d : Seq context (imp p q)) :
    Rule lawsAt (all 140 (all 141 (all 142 (all 143 (all 144 (all 145
      (imp (conj (add 140 141 143) (conj (add 141 142 144) p)) q))))))) := by
  let H := conj (add 140 141 143) (conj (add 141 142 144) p)
  have h : Seq [H,lawsAt] H := Seq.top
  have k := (d.intro.weak.mp (Seq.pair h.first h.second.first)).mp h.second.second
  have a := Seq.gen 145 k.intro (fresh (by decide +kernel))
  have b := Seq.gen 144 a (fresh (by decide +kernel))
  have c := Seq.gen 143 b (fresh (by decide +kernel))
  have v := Seq.gen 142 c (fresh (by decide +kernel))
  exact (Seq.gen 140 (Seq.gen 141 v (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def associate : Rule lawsAt (all 140 (all 141 (all 142 (all 143 (all 144 (all 145
    (imp (conj (add 140 141 143) (conj (add 141 142 144) (add 140 144 145)))
      (add 143 142 145)))))))) := by
  apply close
  have k : Seq context (check 140 144 147 145) :=
    castSeq ((((unique.inst 140 (by decide +kernel)).inst 144 (by decide +kernel)).inst 147
      (by decide +kernel)).inst 145 (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx together _ (fresh (by decide +kernel)) (by decide +kernel)
  let W := conj (add 140 144 147) (add 143 142 147)
  have w : Seq (W::context) W := Seq.top
  have e := (k.weak.mp w.first).second
  have t : Seq (add 140 144 145::W::context) (add 143 142 145) :=
    castSeq (eqMove (e.weak.mp Seq.top) w.second.weak (by decide +kernel)) (by decide +kernel)
  exact t.intro

def expand : Rule lawsAt (all 140 (all 141 (all 142 (all 143 (all 144 (all 145
    (imp (conj (add 140 141 143) (conj (add 141 142 144) (add 143 142 145)))
      (add 140 144 145)))))))) := by
  apply close
  have k : Seq context (check 143 142 147 145) :=
    castSeq ((((unique.inst 143 (by decide +kernel)).inst 142 (by decide +kernel)).inst 147
      (by decide +kernel)).inst 145 (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx together _ (fresh (by decide +kernel)) (by decide +kernel)
  let W := conj (add 140 144 147) (add 143 142 147)
  have w : Seq (W::context) W := Seq.top
  have e := (k.weak.mp w.second).second
  have t : Seq (add 143 142 145::W::context) (add 140 144 145) :=
    castSeq (eqMove (e.weak.mp Seq.top) w.first.weak (by decide +kernel)) (by decide +kernel)
  exact t.intro

#print axioms associate
#print axioms expand
end LTF.UD1.AddAssoc
