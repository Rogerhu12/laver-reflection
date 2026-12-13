import LTF.C.RankStep
import LTF.C.EntryCanon

/-!
# From the hierarchy clause to transitivity of a queried level

The two graph tests use different bound variables and place the condition
j ∈ i on different sides of an existential binder. The same j and B are
kept throughout the conversion.
-/
namespace LTF.C.Hilbert.RankBridge
open Formula
open EntryCanon (query)
open RankRule (D H sub)
open Descent (edge)

def raw :=
  all 1 (all 3 (imp (query H 1 3) (all 15 (iff (mem 15 3)
    (ex 2 (ex 13 (conj (mem 2 1) (conj (query H 2 13) (sub 15 13)))))))))

private def data := conj (mem 2 1) (conj (query H 2 13) (sub 15 13))
private def lower := ex 2 (ex 13 data)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula}

private def entries : Seq Γ (all 21 (all 22 (iff (query H 21 22) (edge H 21 22)))) :=
  Seq.mp.liftTree (.generalize 21 (.generalize 22 EntryCanon.canonical))

private def previous : Seq Γ (iff (query H 2 13) (edge H 2 13)) :=
  ((entries (Γ:=Γ)).inst 2 (by decide)).inst 13 (by decide)

private def current : Seq Γ (iff (query H 1 3) (edge H 1 3)) :=
  ((entries (Γ:=Γ)).inst 1 (by decide)).inst 3 (by decide)

private def forward : Tree (imp lower (RankRule.rhs H 13)) := by
  have v : Seq [lower] (RankRule.rhs H 13) := by
    have t : Seq [lower] lower := Seq.top
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have s : Seq [ex 13 data, lower] (ex 13 data) := Seq.top
    apply Seq.obtainEx s _ (fresh (by decide)) (by decide)
    let Δ := [data,ex 13 data,lower]
    have d : Seq Δ data := Seq.top
    have b : Seq Δ (edge H 2 13) := previous.first.mp d.second.first
    exact Seq.witness 2 (Seq.pair d.first (Seq.witness 13 (Seq.pair b d.second.second)))
  exact v.intro.proof

private def reverse : Tree (imp (RankRule.rhs H 13) lower) := by
  have v : Seq [RankRule.rhs H 13] lower := by
    have t : Seq [RankRule.rhs H 13] (RankRule.rhs H 13) := Seq.top
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have s : Seq [RankRule.before H 13,RankRule.rhs H 13] (RankRule.before H 13) := Seq.top
    apply Seq.obtainEx s.second _ (fresh (by decide)) (by decide)
    let Δ := [RankRule.entry H 13,RankRule.before H 13,RankRule.rhs H 13]
    have d : Seq Δ (RankRule.entry H 13) := Seq.top
    have b : Seq Δ (query H 2 13) := previous.second.mp d.first
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair s.first.weak (Seq.pair b d.second)))
  exact v.intro.proof

/-- The unbounded graph recursion implies its restriction to the common
index set. No closure property of that set is needed in this direction. -/
def rule : Tree (imp raw (RankRule.rankRule H 3 13)) := by
  have v : Seq [raw] (RankRule.rankRule H 3 13) := by
    apply Seq.gen 1 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    let Δ := [edge H 1 3,mem 1 D,raw]
    have r : Seq Δ raw := Seq.top.weak.weak
    have q : Seq Δ (query H 1 3) := current.second.mp Seq.top
    have h : Seq Δ (iff (mem 15 3) lower) := (r.spec.spec.mp q).spec
    apply Seq.gen 15 _ (fresh (by decide))
    exact Seq.pair
      (Seq.intro ((Seq.mp.liftTree forward).mp (h.first.weak.mp Seq.top)))
      (Seq.intro (h.second.weak.mp ((Seq.mp.liftTree reverse).mp Seq.top)))
  exact v.intro.proof

/-- A value at slot 31 queried by the index at slot 30 is transitive
whenever 30 belongs to the transitive domain D. -/
def level : Tree (imp raw (imp (transitive D) (imp (mem 30 D)
    (imp (query H 30 31) (RankStep.levelTransitive 31))))) := by
  let Δ := [query H 30 31,mem 30 D,transitive D,raw]
  let p := imp RankStep.hypotheses RankStep.allGood
  have t : Tree p := Tree.omitBind p p.bound RankStep.transitivity
  have r : Seq Δ raw := Seq.top.weak.weak.weak
  have tr : Seq Δ (transitive D) := Seq.top.weak.weak
  have i : Seq Δ (mem 30 D) := Seq.top.weak
  have q : Seq Δ (query H 30 31) := Seq.top
  have e : Seq Δ (iff (query H 30 31) (edge H 30 31)) :=
    ((entries (Γ:=Δ)).inst 30 (by decide)).inst 31 (by decide)
  have allG : Seq Δ RankStep.allGood :=
    (Seq.mp.liftTree t).mp (Seq.pair tr ((Seq.mp.liftTree rule).mp r))
  have a : Seq Δ (imp (mem 30 D) (RankStep.good 30)) := allG.inst 30 (by decide)
  have b : Seq Δ (imp (edge H 30 31) (RankStep.levelTransitive 31)) :=
    (a.mp i).inst 31 (by decide)
  exact (b.mp (e.first.mp q)).intro.intro.intro.intro.proof

end LTF.C.Hilbert.RankBridge
