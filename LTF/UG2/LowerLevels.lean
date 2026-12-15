import LTF.UG2.Square

/-! Adapted from integration/UG3, LTF/UG3/Layer.lean.
Identify a separately presented small stage with the corresponding
entry of the large hierarchy, using the successor as common domain. -/
namespace LTF.UG2.Square
open LTF.C LTF.C.Hilbert LTF.U1
open Geometry (layered layer)
open LTF.C.Hilbert.Formula
open RankRule (H G D)
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def smallGraph (i v d g : Nat) := conj (succAt i d)
  (conj (Coordinate.total g d) (conj (query g i v) (Endpoint.rule g)))

def bareGraph : Rule OpenB.domainStage (ex D (ex G (smallGraph 1 3 D G))) := by
  let p := OpenB.domainStage
  let b := OpenB.topCore 1 3
  have h : Seq [p] (ex 6 (ex 7 b)) := Seq.top
  have z : Seq [p] (ex 6 (ex 7 (smallGraph 1 3 6 7))) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let Γ := [b,ex 7 b,p]
    have u : Seq Γ b := Seq.top
    have f : Seq Γ (Coordinate.total 7 6) := Alpha.convert u.second.first.second (by decide +kernel)
    have q : Seq Γ (query 7 1 3) := Alpha.convert u.second.second.first (by decide +kernel)
    have r : Seq Γ (Endpoint.rule 7) :=
      (Seq.mp.liftTree (Alpha.sound 64 (OpenB.read (B.ArithGraph.univ (B.ArithGraph.univ
        (B.ArithGraph.arr (B.ArithGraph.entry (7 : Fin 10) 8 9)
          (B.EmbeddingFormula.rankRule 7 8 9))))) (Endpoint.rule 7) (by decide +kernel))).mp u.second.second.second
    exact Seq.witness 6 (Seq.witness 7 (Seq.pair u.first (Seq.pair f (Seq.pair q r))))
  exact ((Seq.mp.liftTree (Alpha.sound 64 (ex 6 (ex 7 (smallGraph 1 3 6 7)))
    (ex D (ex G (smallGraph 1 3 D G))) (by decide +kernel))).mp z).intro.proof

private def small := smallGraph 128 121 D G
private def lower := layer 128 121

def graphAt : Rule lower (ex D (ex G small)) := by
  let s := OpenB.read (B.EmbeddingFormula.rankStage (128 : Fin 140) 121)
  let t := (OpenB.domainStage.change 1 128).change 3 121
  have h : Seq [lower] lower := Seq.top
  have e : Seq [lower] (imp t (ex D (ex G small))) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 bareGraph))).inst 128
      (by decide +kernel)).inst 121 (by decide +kernel)
  exact (e.mp ((Seq.mp.liftTree (Alpha.sound 96 s t (by decide +kernel))).mp h.second)).intro.proof

private def within := conj (mem 128 27) (conj (Endpoint.trans 128) small)

private def earlier : Rule (conj readyRank within) (RankRule.total H 13) := by
  let p := conj readyRank within
  let Γ := [mem 2 D,p]
  have h : Seq Γ p := Seq.top.weak
  have t : Seq Γ (imp (mem 128 27) (all 41 (imp (mem 41 128) (mem 41 27)))) :=
    h.first.second.inst 128 (by decide +kernel)
  have a : Seq Γ (imp (mem 2 128) (mem 2 27)) := (t.mp h.second.first).inst 2 (by decide +kernel)
  have s : Seq Γ (iff (mem 2 D) (imp (neg (mem 2 128)) (eq 2 128))) :=
    h.second.second.second.first.inst 2 (by decide +kernel)
  have n : Seq (neg (mem 2 27)::Γ) (neg (mem 2 128)) :=
    Seq.deny (a.weak.weak.mp Seq.top) Seq.top.weak
  have k : Seq (neg (mem 2 27)::Γ) (neg (mem 128 27)) :=
    eqMove ((s.first.mp Seq.top).weak.mp n) Seq.top rfl
  have i := Seq.raa h.second.first.weak k
  have m : Seq Γ (imp (mem 2 27) (ex 37 (query H 2 37))) :=
    h.first.first.second.second.first.inst 2 (by decide +kernel)
  have v : Seq Γ (ex 13 (query H 2 13)) := Alpha.convert (m.mp i) (by decide +kernel)
  have e : Seq Γ (iff (query H 2 13) (edge H 2 13)) :=
    ((Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))).inst 2
      (by decide +kernel)).inst 13 (by decide +kernel)
  have y : Seq Γ (ex 13 (edge H 2 13)) := by
    apply Seq.obtainEx v _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 13 (e.first.weak.mp Seq.top)
  exact (Seq.gen 2 y.intro (fresh (by decide +kernel))).intro.proof

private def smaller : Rule small (RankRule.total G 14) := by
  let Γ := [mem 2 D,small]
  have s : Seq Γ small := Seq.top.weak
  have u : Seq Γ (imp (mem 2 D) (ex 37 ((LevelQuery.unique G).change 36 2))) :=
    s.second.first.inst 2 (by decide +kernel)
  have e : Seq Γ (iff (query G 2 37) (edge G 2 37)) :=
    (((Seq.mp.liftTree (.generalize 21 (.generalize 22 (.generalize 20
      EntryCanon.canonical)))).inst 2 (by decide +kernel)).inst 37 (by decide +kernel)).inst G (by decide +kernel)
  have h : Seq Γ (ex 37 (edge G 2 37)) := by
    apply Seq.obtainEx (u.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 (e.first.weak.mp Seq.top.first)
  have t : Seq Γ (ex 14 (edge G 2 14)) := Alpha.convert h (by decide +kernel)
  exact (Seq.gen 2 t.intro (fresh (by decide +kernel))).intro.proof

private def common : Rule (conj readyRank within)
    (conj (mem 128 D) RankRule.conclusion) := by
  let p := conj readyRank within
  have h : Seq [p] p := Seq.top
  have b := h.second.second.second
  have t : Seq [p] (transitive 128) := Alpha.convert h.second.second.first (by decide +kernel)
  have c : Seq [p] (imp (transitive 128) (imp (succAt 128 D)
      (conj (transitive D) (mem 128 D)))) :=
    (Seq.mp.liftTree (.generalize 30 SuccTrans.transfer)).inst 128 (by decide +kernel)
  have x := (c.mp t).mp b.first
  have r := (Seq.mp.liftTree RankBridge.rule).mp h.first.first.first
  have g : Seq [p] (imp (Endpoint.rule G) (RankRule.rankRule G 3 13)) :=
    (Seq.mp.liftTree (.generalize H RankBridge.rule)).inst G (by decide +kernel)
  have a : Seq [p] (RankRule.rankRule G 4 14) :=
    Alpha.convert (g.mp b.second.second.second) (by decide +kernel)
  have y : Seq [p] RankRule.hypotheses := Seq.pair x.first
    (Seq.pair ((Seq.mp.liftTree earlier).mp h) (Seq.pair
      ((Seq.mp.liftTree smaller).mp b) (Seq.pair r a)))
  exact (Seq.pair x.second ((Seq.mp.liftTree RankRule.openProof).mp y)).intro.proof

private def identified : Rule (conj readyRank within) (query H 128 121) := by
  let p := conj readyRank within
  have h : Seq [p] p := Seq.top
  have v := (Seq.mp.liftTree common).mp h
  have d : Seq [p] (imp (mem 128 D) (RankRule.agree 128)) :=
    v.second.inst 128 (by decide +kernel)
  have g : Seq [p] (iff (query G 128 121) (edge G 128 121)) :=
    (((Seq.mp.liftTree (.generalize 21 (.generalize 22 (.generalize 20
      EntryCanon.canonical)))).inst 128 (by decide +kernel)).inst 121 (by decide +kernel)).inst G (by decide +kernel)
  have y := g.first.mp h.second.second.second.second.second.first
  have z : Seq [p] (imp (edge H 128 13) (all 4 (imp (edge G 128 4) (eq 13 4)))) :=
    (d.mp v.first).inst 13 (by decide +kernel)
  have m : Seq [p] (imp (mem 128 27) (ex 37 (query H 128 37))) :=
    h.first.first.second.second.first.inst 128 (by decide +kernel)
  have u : Seq [p] (ex 13 (query H 128 13)) := Alpha.convert (m.mp h.second.first) (by decide +kernel)
  have e : Seq [p] (iff (query H 128 13) (edge H 128 13)) :=
    ((Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))).inst 128
      (by decide +kernel)).inst 13 (by decide +kernel)
  have a : Seq [p] (query H 128 121) := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide +kernel)
    have x : Seq [query H 128 13,p] (imp (edge G 128 121) (eq 13 121)) :=
      (z.weak.mp (e.first.weak.mp Seq.top)).inst 121 (by decide +kernel)
    exact eqMove (x.mp y.weak) Seq.top (by decide +kernel)
  exact a.intro.proof

private def included : Rule (conj readyRank within)
    (conj (mem 121 Height.D) (Endpoint.trans 121)) := by
  let p := conj readyRank within
  have h : Seq [p] p := Seq.top
  have b := h.second.second.second
  have t : Seq [p] (Endpoint.atTop 128 121 D G) :=
    ((((Seq.mp.liftTree Endpoint.both).inst 128 (by decide +kernel)).inst 121 (by decide +kernel)).spec).inst G
      (by decide +kernel)
  have tr := (((t.mp h.second.second.first).mp b.first).mp b.second.second.first).mp
    b.second.second.second
  have z := (Seq.mp.liftTree identified).mp h
  have q : Seq [p] (imp (query H 27 Height.D) (RankPair.rule 27 Height.D)) :=
    (h.first.first.first.inst 27 (by decide +kernel)).inst Height.D (by decide +kernel)
  have y : Seq [p] (iff (mem 121 Height.D) (RankPair.test 27 121)) :=
    (q.mp h.first.first.second.first).inst 121 (by decide +kernel)
  have sub : Seq [p] (RankRule.sub 121 121) := Seq.gen 16 (Seq.self _) (fresh (by decide +kernel))
  have w : Seq [p] (RankPair.test 27 121) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 27 121 2 13)))
    have k : Seq [n,p] n := Seq.top
    have v : Seq [p] (ex 13 (RankPair.earlier 27 121 128 13)) := by
      let m := all 13 (neg (RankPair.earlier 27 121 128 13))
      have j : Seq [m,p] m := Seq.top
      exact Seq.deny (Seq.pair h.second.first (Seq.pair z sub)).weak (j.inst 121 (by decide +kernel))
    exact Seq.deny v.weak (k.inst 128 (by decide +kernel))
  exact (Seq.pair (y.second.mp w) tr).intro.proof

def rankWitness : Rule rankData (ex RankRule.H readyRank) := by
  have r : Seq [] (imp rankData (ex RankRule.H readyRank)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 rankInput))).inst 27
      (by decide +kernel)).inst Height.D (by decide +kernel)
  exact r.proof

def innerLevels : Rule rankData (all 128 (all 121 (imp lower
    (conj (mem 121 Height.D) (Endpoint.trans 121))))) := by
  let Γ := [lower,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have r : Seq Γ lower := Seq.top
  have s := (Seq.mp.liftTree graphAt).mp r
  have d : Seq Γ (LimitPair.down.change 30 27) :=
    Alpha.convert h.first.first.second.first (by decide +kernel)
  have u : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) := d.inst 128 (by decide +kernel)
  have t := u.mp r.first
  have z := (Seq.mp.liftTree rankWitness).mp h
  have a : Seq Γ (conj (mem 121 Height.D) (Endpoint.trans 121)) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx s.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree included).mp (Seq.pair Seq.top.weak.weak
      (Seq.pair r.first.weak.weak.weak (Seq.pair t.weak.weak.weak Seq.top)))
  exact (Seq.gen 128 (Seq.gen 121 a.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof


def layerFacts : Rule layered (all 128 (all 121 (imp lower
    (conj (mem 121 Height.D) (Endpoint.trans 121))))) :=
  LTF.U1.cut fromLayered innerLevels

/-- A single hierarchy supplies the membership test for every independently
    presented sublevel. The equality branch also uses this same hierarchy. -/
def levelRules := all 128 (all 121 (imp (layer 128 121) (RankPair.rule 128 121)))
def downward := LimitPair.down.change 30 27

def rulesAt : Rule (conj downward readyRank) levelRules := by
  let p := conj downward readyRank
  let Γ := [lower,p]
  have h : Seq Γ p := Seq.top.weak
  have r : Seq Γ lower := Seq.top
  have s := (Seq.mp.liftTree graphAt).mp r
  have u : Seq Γ (imp (mem 128 27) (Endpoint.trans 128)) := h.first.inst 128 (by decide +kernel)
  have t := u.mp r.first
  have q : Seq Γ (imp (query H 128 121) (RankPair.rule 128 121)) :=
    (h.second.first.first.inst 128 (by decide +kernel)).inst 121 (by decide +kernel)
  have a : Seq Γ (RankPair.rule 128 121) := by
    apply q.mp
    apply Seq.obtainEx s _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree identified).mp (Seq.pair h.second.weak.weak
      (Seq.pair r.first.weak.weak (Seq.pair t.weak.weak Seq.top)))
  exact (Seq.gen 128 (Seq.gen 121 a.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

def orderData := conj (LimitPair.linear.change 30 27) (conj downward levelRules)

def orderedLevels : Rule layered (ex H orderData) := by
  have h : Seq [layered] layered := Seq.top
  have d : Seq [layered] downward :=
    Alpha.convert h.second.first.first.first.second.first (by decide +kernel)
  have l : Seq [layered] (LimitPair.linear.change 30 27) :=
    Alpha.convert h.second.first.first.first.second.second (by decide +kernel)
  have w : Seq [layered] (ex H orderData) := by
    apply Seq.obtainEx ((Seq.mp.liftTree ranksAt).mp h) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness H (Seq.pair l.weak (Seq.pair d.weak
      ((Seq.mp.liftTree rulesAt).mp (Seq.pair d.weak Seq.top))))
  exact w.intro.proof

end LTF.UG2.Square
