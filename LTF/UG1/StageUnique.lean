import LTF.U1.Boundary

/-! Uniqueness of the level named by a partial hierarchy. The graphs
need only be total below the top index. Compare the lower levels by
RankRule, then apply the recursion once more at that index. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open RankRule (D H G sub)
open Descent (edge)
set_option maxRecDepth 8192

def core (a x h : Nat) := conj (query h a x)
  (conj (all 36 (imp (mem 36 a) (ex 37 (query h 36 37)))) (Endpoint.rule h))

def stage (a x : Nat) := ex 52 (core a x 52)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def basis (a x y h g : Nat) := conj (transitive a)
  (conj (core a x h) (core a y g))

private def input := basis D 50 51 H G

variable {Γ : List Formula}
private def entries : Seq Γ (all 21 (all 22 (all 20
    (iff (query 20 21 22) (edge 20 21 22))))) :=
  Seq.mp.liftTree (.generalize 21 (.generalize 22 (.generalize 20 EntryCanon.canonical)))

private def prevH : Seq Γ (iff (query H 2 13) (edge H 2 13)) :=
  (((entries (Γ := Γ)).inst 2 (by decide +kernel)).inst 13 (by decide +kernel)).spec

private def prevG : Seq Γ (iff (query G 2 14) (edge G 2 14)) :=
  (((entries (Γ := Γ)).inst 2 (by decide +kernel)).inst 14 (by decide +kernel)).inst G (by decide +kernel)

private def totalH : Seq [input] (RankRule.total H 13) := by
  have a : Seq [input] input := Seq.top
  have b : Seq [input] (all 2 (imp (mem 2 D) (ex 13 (query H 2 13)))) :=
    Alpha.convert a.second.first.second.first (by decide +kernel)
  apply Seq.gen 2 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.obtainEx (b.spec.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  exact Seq.witness 13 (prevH.first.mp Seq.top)

private def totalG : Seq [input] (RankRule.total G 14) := by
  have a : Seq [input] input := Seq.top
  have b : Seq [input] (all 2 (imp (mem 2 D) (ex 14 (query G 2 14)))) :=
    Alpha.convert a.second.second.second.first (by decide +kernel)
  apply Seq.gen 2 _ (fresh (by decide +kernel))
  apply Seq.intro
  apply Seq.obtainEx (b.spec.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
  exact Seq.witness 14 (prevG.first.mp Seq.top)

private def compare : Seq [input] RankRule.conclusion := by
  have a : Seq [input] input := Seq.top
  have u : Seq [input] (RankRule.rankRule H 3 13) :=
    (Seq.mp.liftTree RankBridge.rule).mp a.second.first.second.second
  have v : Seq [input] (imp (Endpoint.rule G) (RankRule.rankRule G 3 13)) :=
    (Seq.mp.liftTree (.generalize H RankBridge.rule)).inst G (by decide +kernel)
  have w : Seq [input] (RankRule.rankRule G 4 14) :=
    Alpha.convert (v.mp a.second.second.second.second) (by decide +kernel)
  have h : Seq [input] RankRule.hypotheses :=
    Seq.pair a.first (Seq.pair totalH (Seq.pair totalG (Seq.pair u w)))
  exact (Seq.mp.liftTree RankRule.openProof).mp h

private def data (g b : Nat) := conj (mem 2 D) (conj (query g 2 b) (sub 15 b))
private def lower (g b : Nat) := ex 2 (ex b (data g b))

private def descend : Seq [input] (imp (lower H 13) (lower G 14)) := by
  have a : Seq [input] (all 2 (imp (mem 2 D)
      (all 13 (imp (edge H 2 13) (all 14 (imp (edge G 2 14) (eq 13 14))))))) :=
    Alpha.convert compare (by decide +kernel)
  apply Seq.intro
  have l : Seq [lower H 13,input] (lower H 13) := Seq.top
  apply Seq.obtainEx l _ (fresh (by decide +kernel)) (by decide +kernel)
  have r : Seq [ex 13 (data H 13),lower H 13,input] (ex 13 (data H 13)) := Seq.top
  apply Seq.obtainEx r _ (fresh (by decide +kernel)) (by decide +kernel)
  let Δ := [data H 13,ex 13 (data H 13),lower H 13,input]
  have u : Seq Δ (data H 13) := Seq.top
  have v : Seq Δ (ex 14 (edge G 2 14)) := totalG.spec.weak.weak.weak.mp u.first
  apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
  let Θ := edge G 2 14::Δ
  have h : Seq Δ (edge H 2 13) := prevH.first.mp u.second.first
  have g : Seq Θ (edge G 2 14) := Seq.top
  have e : Seq Θ (eq 13 14) :=
    (((a.spec.weak.weak.weak.mp u.first).spec.mp h).spec.weak.mp g)
  have t : Seq Θ (sub 15 14) :=
    ((Seq.ax (.eqChange 13 14 (sub 15 13) (by decide +kernel))).mp e).mp u.second.second.weak
  exact Seq.witness 2 (Seq.witness 14
    (Seq.pair u.first.weak (Seq.pair (prevG.second.mp g) t)))

private def includeOne : Rule input (imp (mem 15 50) (mem 15 51)) := by
  have a : Seq [input] input := Seq.top
  have h := a.second.first
  have g := a.second.second
  have u : Seq [input] (imp (query H D 50)
      (all 15 (iff (mem 15 50) (lower H 13)))) :=
    (h.second.second.inst D (by decide +kernel)).inst 50 (by decide +kernel)
  have v : Seq [input] (imp (query G D 51)
      (all 15 (iff (mem 15 51) (lower G 13)))) :=
    (g.second.second.inst D (by decide +kernel)).inst 51 (by decide +kernel)
  have y : Seq [input] (iff (mem 15 51) (lower G 14)) :=
    Alpha.convert (v.mp g.first).spec (by decide +kernel)
  have z := y.second.weak.mp (descend.weak.mp ((u.mp h.first).spec.first.weak.mp Seq.top))
  exact z.intro.intro.proof

private def bothWays : Rule (basis 90 91 92 52 53) (eq 91 92) := by
  let Δ := [basis 90 91 92 52 53]
  have a : Seq Δ (basis 90 91 92 52 53) := Seq.top
  have t := Tree.generalize D (Tree.generalize 50 (Tree.generalize 51
    (Tree.generalize H (Tree.generalize G includeOne))))
  have k := (Seq.mp.liftTree (Δ := Δ) t).inst 90 (by decide +kernel)
  have u : Seq Δ (imp (basis 90 91 92 52 53) (imp (mem 15 91) (mem 15 92))) :=
    (((k.inst 91 (by decide +kernel)).inst 92 (by decide +kernel)).inst
      52 (by decide +kernel)).inst 53 (by decide +kernel)
  have v : Seq Δ (imp (basis 90 92 91 53 52) (imp (mem 15 92) (mem 15 91))) :=
    (((k.inst 92 (by decide +kernel)).inst 91 (by decide +kernel)).inst
      53 (by decide +kernel)).inst 52 (by decide +kernel)
  have b := Seq.pair a.first (Seq.pair a.second.second a.second.first)
  have c := Seq.gen 15 (Seq.pair (u.mp a) (v.mp b)) (fresh (by decide +kernel))
  have e : Seq Δ (all 2 (iff (mem 2 91) (mem 2 92))) := Alpha.convert c (by decide +kernel)
  have f : Seq Δ (imp (all 2 (iff (mem 2 91) (mem 2 92))) (eq 91 92)) :=
    ((Seq.ax .ext).inst 91 (by decide +kernel)).inst 92 (by decide +kernel)
  exact (f.mp e).intro.proof

def unique : Rule (conj (transitive 90) (conj (stage 90 91) (stage 90 92))) (eq 91 92) := by
  let p := conj (transitive 90) (conj (stage 90 91) (stage 90 92))
  have a : Seq [p] p := Seq.top
  have g : Seq [p] (ex 53 (core 90 92 53)) :=
    (Seq.mp.liftTree (Alpha.sound 64 (stage 90 92) (ex 53 (core 90 92 53))
      (by decide +kernel))).mp a.second.second
  have t : Seq [p] (eq 91 92) := by
    apply Seq.obtainEx a.second.first _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx g.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree bothWays).mp
      (Seq.pair a.first.weak.weak (Seq.pair Seq.top.weak Seq.top))
  exact t.intro.proof

end LTF.UG1.Stage
