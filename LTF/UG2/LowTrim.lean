import LTF.UG2.LowMembers

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/Trim.lean. -/
/-! Restrict a comparison graph to X with range J(X).
Separation takes place on the original graph. The restricted graph
is not assumed to lie in either rank model. -/
namespace LTF.UG2.LowProof
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open EntryCanon (query)
open Coordinate (total)
open Descent (edge)
open Height (D)
open AtomicClause (maps)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt)

private def existsContainer : Tree (ex 31 (mem 53 31)) := by
  have a : Seq [] (ex 2 (Restriction.unordered 2 53 53 3)) :=
    ((Seq.ax .pair).inst 53 (by decide)).inst 53 (by decide)
  let p := Restriction.unordered 31 53 53 3
  have b : Seq [] (ex 31 p) := Alpha.convert a (by decide)
  have t : Seq [p] p := Seq.top
  have s : Seq [p] (iff (mem 53 31) (imp (neg (eq 53 53)) (eq 53 53))) :=
    t.inst 53 (by decide)
  have v := s.second.mp (Seq.intro (Seq.ax (.refl 53)))
  exact (Seq.obtainEx b (Seq.witness 31 v) (fresh (by decide)) (by decide)).proof

private def raw : Rule (total 52 51) (imp TruncatedMap.rangeOn
    (ex 53 (conj Truncated.agrees (maps 53 51 54)))) := by
  let Γ := [TruncatedMap.rangeOn,total 52 51]
  have a : Seq Γ (total 52 51) := Seq.top.weak
  have b : Seq Γ TruncatedMap.rangeOn := Seq.top
  have t : Seq Γ (ex 53 (conj Truncated.agrees (maps 53 51 54))) := by
    apply Seq.obtainEx (Seq.mp.liftTree Truncated.separate) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree existsContainer) _ (fresh (by decide)) (by decide)
    let Δ := mem 53 31::Truncated.definition::Γ
    have d : Seq Δ Truncated.definition := Seq.top.weak
    have m : Seq Δ (mem 53 31) := Seq.top
    have r := ((((Seq.mp.liftTree TruncatedMap.fromDefinition).mp d).mp m).mp
      a.weak.weak).mp b.weak.weak
    exact Seq.witness 53 (Seq.pair r.first.second.second.second r.second)
  exact t.intro.intro.proof

private def agree : Rule Truncated.agrees (agreesAt 51 52 53) := by
  let Γ := [mem 104 51,Truncated.agrees]
  have h : Seq Γ Truncated.agrees := Seq.top.weak
  have a : Seq Γ (imp (mem 104 51) (all 38 (iff (query 53 104 38) (query 52 104 38)))) :=
    h.inst 104 (by decide)
  have b : Seq Γ (iff (query 53 104 105) (query 52 104 105)) :=
    (a.mp Seq.top).inst 105 (by decide)
  have f := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have x : Seq Γ (iff (query 52 104 105) (edge 52 104 105)) :=
    (((Seq.mp.liftTree f).inst 52 (by decide)).inst 104 (by decide)).inst 105 (by decide)
  have y : Seq Γ (iff (query 53 104 105) (edge 53 104 105)) :=
    (((Seq.mp.liftTree f).inst 53 (by decide)).inst 104 (by decide)).inst 105 (by decide)
  have l := Seq.intro (y.first.weak.mp (b.second.weak.mp (x.second.weak.mp Seq.top)))
  have r := Seq.intro (x.first.weak.mp (b.first.weak.mp (y.second.weak.mp Seq.top)))
  have z := Seq.gen 105 (Seq.pair l r) (fresh (by decide))
  exact (Seq.gen 104 z.intro (fresh (by decide))).intro.proof

private def onImage : Rule (CriticalMove.members.change 5 52) (imp (edge 52 51 54)
    TruncatedMap.rangeOn) := by
  let p := CriticalMove.members.change 5 52
  let Γ := [query 52 37 38,mem 37 51,edge 52 51 54,p]
  have h : Seq Γ p := Seq.top.weak.weak.weak
  have a : Seq Γ (iff (query 52 51 54) (edge 52 51 54)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 52 (by decide)).inst 51 (by decide)).inst 54 (by decide)
  have b : Seq Γ (imp (conj (query 52 37 38) (query 52 51 54))
      (iff (mem 37 51) (mem 38 54))) :=
    (((h.inst 37 (by decide)).inst 51 (by decide)).inst 38 (by decide)).inst 54 (by decide)
  have u := (b.mp (Seq.pair Seq.top (a.second.mp Seq.top.weak.weak))).first.mp Seq.top.weak
  have v := Seq.gen 38 u.intro (fresh (by decide))
  exact (Seq.gen 37 v.intro (fresh (by decide))).intro.intro.proof

def restriction (j x y k : Nat) := conj (agreesAt x j k) (maps k x y)
private def required (j : Nat) := conj (total j D) (CriticalMove.members.change 5 j)

def trim : Tree (all 52 (all 51 (all 54 (imp (required 52) (imp (RankRule.sub 51 D)
    (imp (edge 52 51 54) (ex 53 (restriction 52 51 54 53)))))))) := by
  let Γ := [edge 52 51 54,RankRule.sub 51 D,required 52]
  have h : Seq Γ (required 52) := Seq.top.weak.weak
  have s : Seq Γ (RankRule.sub 51 D) := Seq.top.weak
  have a : Seq Γ (imp (mem 36 51) (mem 36 D)) := s.inst 36 (by decide)
  have t : Seq Γ (total 52 51) :=
    Seq.gen 36 (Seq.intro (h.first.spec.weak.mp (a.weak.mp Seq.top))) (fresh (by decide))
  have r := ((Seq.mp.liftTree onImage).mp h.second).mp Seq.top
  have e := ((Seq.mp.liftTree raw).mp t).mp r
  have y : Seq Γ (ex 53 (restriction 52 51 54 53)) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    let p := conj Truncated.agrees (maps 53 51 54)
    have w : Seq (p::Γ) p := Seq.top
    exact Seq.witness 53 (Seq.pair ((Seq.mp.liftTree agree).mp w.first) w.second)
  exact .generalize 52 (.generalize 51 (.generalize 54 y.intro.intro.intro.proof))

def comparisonFacts : Rule (valid 108 106) (conj (total 108 D) (CriticalMove.members.change 5 108)) := by
  let p := valid 108 106
  have h : Seq [p] p := Seq.top
  have m := (Seq.mp.liftTree LowMap.actualMembers).mp h.second.second.second.first
  have t : Seq [p] (total 108 D) :=
    Alpha.convert h.second.second.second.first.first.first.second (by decide)
  exact (Seq.pair t m).intro.proof

end LTF.UG2.LowProof
