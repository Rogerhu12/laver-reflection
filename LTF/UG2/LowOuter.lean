import LTF.UG2.LowMembers

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/SmallGraph.lean. -/
/-! Restrict the comparison map to V_d. The graph of the original map
need not be an element of the receiving rank. Its values on V_d lie
in the single image of V_d, which supplies the second bound. -/
namespace LTF.UG2.LowProof
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open LTF.U1.Geometry (valid layer layered seed)
open Relation (fresh)
open Small (le rank agreesAt)
open EntryCanon (query)
open Descent (edge)
open Height (D)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def common : Rule Square.rankData (ex 20 Square.levelRules) := by
  have h : Seq [Square.rankData] Square.rankData := Seq.top
  have t : Seq [Square.rankData] Square.downward :=
    Alpha.convert h.first.first.second.first (by decide)
  have v : Seq [Square.rankData] (ex 20 Square.levelRules) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Square.rankWitness).mp h) _ (fresh (by decide)) (by decide)
    exact Seq.witness 20 ((Seq.mp.liftTree Square.rulesAt).mp (Seq.pair t.weak Seq.top))
  exact v.intro.proof

private def inSource (i a : Fin 140) := conj (mem i.val 82) (rank i a)
private def sourceRules := all 128 (all 121 (imp (inSource 128 121) (RankPair.rule 128 121)))
private def ambient := (Square.rankData.change 27 82).change D 84

private def baseLambda := conj (OpenB.read (B.EmbeddingFormula.limit (82 : Fin 100)))
  (OpenB.read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84))
private def atLambdaRank : Rule baseLambda ambient := Alpha.sound 96 _ _ (by decide +kernel)
private def unroll : Rule ambient (ex 20 sourceRules) := by
  have z : Seq [] (imp ambient (ex 20 sourceRules)) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize D common))).inst 82
      (by decide +kernel)).inst 84 (by decide +kernel)
  exact z.proof
private def atLambda : Rule seed (ex 20 sourceRules) := by
  let s := conj (OpenB.read (B.EmbeddingFormula.limit (82 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84))
  have h : Seq [seed] seed := Seq.top
  have t := h.second.first
  have r : Seq [seed] s := Seq.pair t.first t.second.second.second.second.first
  exact ((Seq.mp.liftTree (LTF.U1.cut atLambdaRank unroll)).mp r).intro.proof

private def chainEnd : Rule seed (mem 90 82) := by
  have h : Seq [seed] seed := Seq.top
  have t := h.second.second.second
  have r : Seq [seed] (all 60 (all 61 (imp (query 87 60 61) (mem 61 82)))) :=
    Alpha.convert t.first.first.second (by decide)
  have u : Seq [seed] (imp (query 87 81 90) (mem 90 82)) :=
    (r.inst 81 (by decide)).inst 90 (by decide)
  have e : Seq [seed] (iff (query 87 81 90) (edge 87 81 90)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 87 (by decide)).inst 81 (by decide)).inst 90 (by decide)
  exact (u.mp (e.second.mp t.second.second.second.first)).intro.proof

private def order (a b : Nat) := all 2 (imp (mem 2 a) (mem 2 b))

/-- The non-strict case uses equality substitution, so a representative
at the very top is allowed. -/
private def indexOrder : Rule (conj (transitive 90) (le 106 90)) (order 106 90) := by
  let p := conj (transitive 90) (le 106 90)
  let Γ := [neg (mem 2 90),mem 2 106,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have n : Seq Γ (neg (mem 2 90)) := Seq.top
  have i : Seq Γ (mem 2 106) := Seq.top.weak
  have a : Seq Γ (imp (mem 106 90) (order 106 90)) := h.first.inst 106 (by decide)
  have k := h.second.mp (Seq.deny ((a.weak.mp Seq.top).spec.mp i.weak) n.weak)
  have v : Seq Γ (mem 2 90) := eqMove k i rfl
  exact (Seq.gen 2 (Seq.raa v n).intro (fresh (by decide))).intro.proof

private def within : Rule (conj (transitive 82) (mem 90 82)) (imp (le 106 90) (mem 106 82)) := by
  let p := conj (transitive 82) (mem 90 82)
  let Γ := [neg (mem 106 82),le 106 90,p]
  have h : Seq Γ p := Seq.top.weak.weak
  have e : Seq Γ (le 106 90) := Seq.top.weak
  have n : Seq Γ (neg (mem 106 82)) := Seq.top
  have a : Seq Γ (imp (mem 90 82) (order 90 82)) := h.first.inst 90 (by decide)
  have b : Seq Γ (imp (mem 106 90) (mem 106 82)) := (a.mp h.second).inst 106 (by decide)
  have z := e.mp (Seq.deny (b.weak.mp Seq.top) n.weak)
  have w : Seq Γ (neg (mem 90 82)) := eqMove z n rfl
  exact (Seq.raa h.second w).intro.intro.proof

private def inc := all 120 (imp (mem 120 107) (mem 120 91))
private def levels := conj (inSource 106 107) (conj (inSource 90 91) (order 106 90))

private def includeRanks : Rule (conj sourceRules levels) inc := by
  let p := conj sourceRules levels
  let Γ := [mem 120 107,p]
  have h : Seq Γ p := Seq.top.weak
  have l : Seq Γ (imp (inSource 106 107) (RankPair.rule 106 107)) :=
    (h.first.inst 106 (by decide)).inst 107 (by decide)
  have r : Seq Γ (imp (inSource 90 91) (RankPair.rule 90 91)) :=
    (h.first.inst 90 (by decide)).inst 91 (by decide)
  have a : Seq Γ (iff (mem 120 107) (RankPair.test 106 120)) :=
    (l.mp h.second.first).inst 120 (by decide)
  have b : Seq Γ (iff (mem 120 91) (RankPair.test 90 120)) :=
    (r.mp h.second.second.first).inst 120 (by decide)
  have k : Seq Γ (RankPair.test 90 120) := by
    apply Seq.obtainEx (a.first.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let q := RankPair.earlier 106 120 2 13
    have z : Seq (q::ex 13 q::Γ) q := Seq.top
    have i := h.second.second.second.spec.weak.weak.mp z.first
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair i z.second))
  exact (Seq.gen 120 (b.second.mp k).intro (fresh (by decide))).intro.proof

private def smallTarget := conj (le 106 90) (rank 106 107)

private def target : Rule (valid 108 106) smallTarget := by
  let q := OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107)
  have h : Seq [valid 108 106] (valid 108 106) := Seq.top
  have r : Seq [valid 108 106] (rank 106 107) :=
    (Seq.mp.liftTree (Alpha.sound 96 q (rank 106 107) (by decide))).mp h.second.second.first
  exact (Seq.pair h.first r).intro.proof

private def nesting : Rule layered (imp smallTarget inc) := by
  let Γ := [smallTarget,layered]
  have h : Seq Γ layered := Seq.top.weak
  have g : Seq Γ smallTarget := Seq.top
  have t : Seq Γ (transitive 82) := Alpha.convert h.first.second.first.first.first.first (by decide)
  have u : Seq Γ (transitive 90) := Alpha.convert h.second.first.second.second.first.first (by decide)
  have z := (Seq.mp.liftTree chainEnd).mp h.first
  have i := ((Seq.mp.liftTree within).mp (Seq.pair t z)).mp g.first
  let q := OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91)
  have r : Seq Γ (rank 90 91) :=
    (Seq.mp.liftTree (Alpha.sound 96 q (rank 90 91) (by decide))).mp h.second.second.second.first
  have e := (Seq.mp.liftTree indexOrder).mp (Seq.pair u g.first)
  have m : Seq Γ levels := Seq.pair (Seq.pair i g.second) (Seq.pair (Seq.pair z r) e)
  have a : Seq Γ inc := by
    apply Seq.obtainEx ((Seq.mp.liftTree atLambda).mp h.first) _ (fresh (by decide)) (by decide)
    exact (Seq.mp.liftTree includeRanks).mp (Seq.pair Seq.top m.weak)
  exact a.intro.intro.proof

def included : Rule layered (imp (valid 108 106) (all 120 (imp (mem 120 107) (mem 120 91)))) := by
  have h : Seq [valid 108 106,layered] layered := Seq.top.weak
  exact (((Seq.mp.liftTree nesting).mp h).mp ((Seq.mp.liftTree target).mp Seq.top)).intro.intro.proof

private def eta := LTF.C.Hilbert.Envelope.allCuts 91
private def transAt (v : Nat) := Endpoint.trans v
private def rankParts := conj (transAt D) (conj (transAt 91) (conj (mem D 91) eta))

private def levelFacts : Rule (conj OpenB.low OpenB.domainStage)
    (conj (Endpoint.trans 3) (LTF.C.Hilbert.Envelope.allCuts 3)) := by
  let p := conj OpenB.low OpenB.domainStage
  have h : Seq [p] p := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree OpenB.transitiveDomain).mp h)
    ((Seq.mp.liftTree InternalCut.domain).mp h).second).intro.proof

private def bounds : Rule layered rankParts := by
  let q := conj (OpenB.read (B.EmbeddingFormula.limit (90 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  let p := ((conj OpenB.low OpenB.domainStage).change 1 90).change 3 91
  have h : Seq [layered] layered := Seq.top
  have b : Seq [layered] q := Seq.pair h.second.first.second.second h.second.second.second.first
  have r := (Seq.mp.liftTree (Alpha.sound 96 q p (by decide))).mp b
  have k : Seq [layered] (imp p (conj (Endpoint.trans 91) eta)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 levelFacts))).inst 90
      (by decide)).inst 91 (by decide)
  have l : Seq [layered] (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have a := l.mp ((Seq.mp.liftTree Square.fromLayered).mp h)
  exact (Seq.pair a (Seq.pair (k.mp r).first (Seq.pair h.second.second.second.second.first
    (k.mp r).second))).intro.proof

private def localBounds := conj (mem 117 D) (conj (mem 117 91)
  (all 36 (imp (mem 36 117) (mem 36 D))))

private def domain : Rule layered (imp (layer 116 117) localBounds) := by
  let Γ := [layer 116 117,layered]
  have h : Seq Γ layered := Seq.top.weak
  have r := (Seq.mp.liftTree bounds).mp h
  have q : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 116 (by decide)).inst 117 (by decide)
  have z := (q.mp (Seq.top : Seq Γ (layer 116 117))).first
  have a : Seq Γ (imp (mem D 91) (all 41 (imp (mem 41 D) (mem 41 91)))) :=
    r.second.first.inst D (by decide)
  have e : Seq Γ (imp (mem 117 D) (mem 117 91)) := (a.mp r.second.second.first).inst 117 (by decide)
  have b : Seq Γ (imp (mem 117 D) (all 41 (imp (mem 41 117) (mem 41 D)))) :=
    r.first.inst 117 (by decide)
  have s : Seq Γ (all 36 (imp (mem 36 117) (mem 36 D))) := Alpha.convert (b.mp z) (by decide)
  exact (Seq.pair z (Seq.pair (e.mp z) s)).intro.intro.proof

private def mapping := conj (Coordinate.total 108 D)
  (all 117 (all 120 (imp (query 108 117 120) (mem 120 107))))
private def law := conj mapping (CriticalMove.members.change 5 108)

private def laws : Rule (valid 108 106) law := by
  let p := valid 108 106
  have h : Seq [p] p := Seq.top
  have a : Seq [p] LowMap.actual := h.second.second.second.first
  have t : Seq [p] (Coordinate.total 108 D) := Alpha.convert a.first.first.second (by decide)
  have r : Seq [p] (all 117 (all 120 (imp (query 108 117 120) (mem 120 107)))) :=
    Alpha.convert a.first.second (by decide)
  exact (Seq.pair (Seq.pair t r) ((Seq.mp.liftTree LowMap.actualMembers).mp a)).intro.proof

private def rangeOn := all 37 (imp (mem 37 117)
  (all 38 (imp (query 108 37 38) (mem 38 120))))

private def rangeBound : Rule (CriticalMove.members.change 5 108)
    (imp (query 108 117 120) rangeOn) := by
  let p := CriticalMove.members.change 5 108
  let Γ := [query 108 37 38,mem 37 117,query 108 117 120,p]
  have h : Seq Γ p := Seq.top.weak.weak.weak
  have k : Seq Γ (imp (conj (query 108 37 38) (query 108 117 120))
      (iff (mem 37 117) (mem 38 120))) :=
    (((h.inst 37 (by decide)).inst 117 (by decide)).inst 38 (by decide)).inst 120 (by decide)
  have d := (k.mp (Seq.pair (Seq.top : Seq Γ (query 108 37 38)) Seq.top.weak.weak)).first.mp
    (Seq.top.weak : Seq Γ (mem 37 117))
  have z := Seq.gen 38 d.intro (fresh (by decide))
  exact (Seq.gen 37 z.intro (fresh (by decide))).intro.intro.proof

private def exactRange := conj (mem 120 91) rangeOn
private def bounded := conj localBounds (conj inc law)

private def image : Rule bounded (ex 120 exactRange) := by
  have h : Seq [bounded] bounded := Seq.top
  have a := h.second.second.first
  have z : Seq [bounded] (imp (mem 117 D) (ex 37 ((LevelQuery.unique 108).change 36 117))) :=
    a.first.inst 117 (by decide)
  have e : Seq [bounded] (ex 37 (query 108 117 37)) := by
    apply Seq.obtainEx (z.mp h.first.first) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  have u : Seq [bounded] (ex 120 (query 108 117 120)) := Alpha.convert e (by decide)
  have r := (Seq.mp.liftTree rangeBound).mp h.second.second.second
  have d : Seq [bounded] (ex 120 exactRange) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    have t : Seq [query 108 117 120,bounded] (query 108 117 120) := Seq.top
    have i := h.second.first.spec.weak.mp (a.second.spec.spec.weak.mp t)
    exact Seq.witness 120 (Seq.pair i (r.weak.mp t))
  exact d.intro.proof

private def onCut : Rule bounded (Coordinate.total 108 117) := by
  have h : Seq [bounded] bounded := Seq.top
  have k := h.first.second.second.spec
  have a := h.second.second.first.first.spec
  exact (Seq.gen 36 (Seq.intro (a.weak.mp (k.weak.mp Seq.top))) (fresh (by decide))).intro.proof

private def recover : Rule TruncatedMap.output (ex 53 (conj (mem 53 31) Truncated.agrees)) := by
  let p := conj Truncated.result (Tuple.maps 53 51 54)
  have h : Seq [p] p := Seq.top
  exact Stage.liftEx 53 (Seq.pair h.first.second.first h.first.second.second.second).intro.proof

private def reader := all 37 (imp (mem 37 117)
  (all 38 (iff (query 53 37 38) (query 108 37 38))))
private def raw := ex 53 (conj (mem 53 91) reader)
private def tests := conj (conj (mem 117 91) (mem 120 91))
  (conj (Coordinate.total 108 117) rangeOn)
private def answer := ex 119 (conj (mem 119 91) (agreesAt 117 108 119))

private def trim : Rule eta (imp tests raw) := by
  let Γ := [tests,eta]
  have h : Seq Γ eta := Seq.top.weak
  let out := (((TruncatedMap.output.change 31 91).change 51 117).change 52 108).change 54 120
  have k : Seq Γ (imp tests out) :=
    ((h.inst 117 (by decide)).inst 108 (by decide)).inst 120 (by decide)
  have f : Seq Γ (imp out raw) :=
    ((((Seq.mp.liftTree (.generalize 31 (.generalize 51 (.generalize 52 (.generalize 54 recover))))).inst
      91 (by decide)).inst 117 (by decide)).inst 108 (by decide)).inst 120 (by decide)
  exact (f.mp (k.mp Seq.top)).intro.intro.proof

private def bridge : Rule reader (agreesAt 117 108 53) := by
  let Γ := [mem 104 117,reader]
  have h : Seq Γ reader := Seq.top.weak
  have r : Seq Γ (imp (mem 104 117) (all 38 (iff (query 53 104 38) (query 108 104 38)))) :=
    h.inst 104 (by decide)
  have k : Seq Γ (iff (query 53 104 105) (query 108 104 105)) :=
    (r.mp Seq.top).inst 105 (by decide)
  have u : Seq Γ (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical)))
  have a : Seq Γ (iff (query 53 104 105) (edge 53 104 105)) :=
    ((u.inst 53 (by decide)).inst 104 (by decide)).inst 105 (by decide)
  have b : Seq Γ (iff (query 108 104 105) (edge 108 104 105)) :=
    ((u.inst 108 (by decide)).inst 104 (by decide)).inst 105 (by decide)
  have z := Seq.pair (Seq.intro (a.first.weak.mp (k.second.weak.mp (b.second.weak.mp Seq.top))))
    (Seq.intro (b.first.weak.mp (k.first.weak.mp (a.second.weak.mp Seq.top))))
  exact (Seq.gen 104 (Seq.gen 105 z (fresh (by decide))).intro (fresh (by decide))).intro.proof

private def readBack : Rule raw answer := by
  let p := conj (mem 53 91) reader
  have h : Seq [p] p := Seq.top
  have r := Seq.pair h.first ((Seq.mp.liftTree bridge).mp h.second)
  have v : Rule (ex 53 (conj (mem 53 91) (agreesAt 117 108 53))) answer :=
    Alpha.sound 64 _ _ (by decide)
  exact cut (Stage.liftEx 53 r.intro.proof) v

private def restrict : Rule (conj eta bounded) answer := by
  let p := conj eta bounded
  have h : Seq [p] p := Seq.top
  have j := (Seq.mp.liftTree onCut).mp h.second
  have k := (Seq.mp.liftTree trim).mp h.first
  have a : Seq [p] raw := by
    apply Seq.obtainEx ((Seq.mp.liftTree image).mp h.second) _ (fresh (by decide)) (by decide)
    have b : Seq [exactRange,p] exactRange := Seq.top
    have w := Seq.pair (Seq.pair h.second.first.second.first.weak b.first) (Seq.pair j.weak b.second)
    exact k.weak.mp w
  exact ((Seq.mp.liftTree readBack).mp a).intro.proof

/-- Both bounds for the cut lie in V_eta, and its graph agrees at every
input of V_d with no qualification on the output. -/
def outerGraph : Rule layered (imp (valid 108 106) (imp (layer 116 117)
    (ex 119 (conj (mem 119 91) (agreesAt 117 108 119))))) := by
  let Γ := [layer 116 117,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have a := ((Seq.mp.liftTree domain).mp h).mp (Seq.top : Seq Γ (layer 116 117))
  have i := ((Seq.mp.liftTree nesting).mp h).mp ((Seq.mp.liftTree target).mp v)
  have t := ((Seq.mp.liftTree bounds).mp h).second.second.second
  have k := Seq.pair a (Seq.pair i ((Seq.mp.liftTree laws).mp v))
  exact ((Seq.mp.liftTree restrict).mp (Seq.pair t k)).intro.intro.intro.proof

end LTF.UG2.LowProof
