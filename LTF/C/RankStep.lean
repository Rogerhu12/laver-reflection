import LTF.C.RankRule

/-!
# Cumulative levels along a membership edge

The domain D need only be transitive. Its elements do not have to be
transitive. In particular j ∈ i cannot be used to infer j ⊆ i.

Every realized level is transitive by the least-counterexample principle.
For a value B at j ∈ i the reflexive inclusion B ⊆ B then yields B ∈ A
at each value A of i, and transitivity of A yields B ⊆ A.
-/
namespace LTF.C.Hilbert.RankStep
open Formula
open Descent (edge)
open RankRule (D H sub entry before rhs rankRule)

def levelTransitive (a : Nat) := all 15 (imp (mem 15 a) (sub 15 a))
def good (i : Nat) := all 3 (imp (edge H i 3) (levelTransitive 3))
def bad := neg (good 0)

/-- Neither totality nor uniqueness of graph values is a premise. -/
def hypotheses := conj (transitive D) (rankRule H 3 13)
def allGood := all 1 (imp (mem 1 D) (good 1))

private theorem names : bad.Names := ⟨by decide,by decide,by decide,by decide,by decide⟩

private def first :=
  conj (conj (mem 1 D) (neg (good 1)))
    (all 2 (imp (mem 2 1) (neg (neg (good 2)))))

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

variable {Γ : List Formula}

private def lower (x : Nat) :=
  ex 2 (conj (mem 2 1) (ex 13 (conj (edge H 2 13) (sub x 13))))

private def ruleAt (r : Seq Γ (rankRule H 3 13)) (i : Seq Γ (mem 1 D))
    (a : Seq Γ (edge H 1 3)) :
    Seq Γ (all 15 (iff (mem 15 3) (rhs H 13))) :=
  (r.spec.mp i).spec.mp a

private def point := [edge H 1 3,first,hypotheses]
private def test := mem 6 15 :: mem 15 3 :: point

/-- At a putative first bad index i, let x ∈ A and y ∈ x.
The rule gives j ∈ i and B at j with x ⊆ B. The minimality statement
gives transitivity of B, so y ∈ B implies y ⊆ B. Reuse j and B in
the rule at i, now tested on y. -/
private def inner : Seq test (mem 6 3) := by
  have yx : Seq test (mem 6 15) := Seq.top
  have xa : Seq test (mem 15 3) := Seq.top.weak
  have a : Seq test (edge H 1 3) := Seq.top.weak.weak
  have m : Seq test first := Seq.top.weak.weak.weak
  have p : Seq test hypotheses := Seq.top.weak.weak.weak.weak
  have r := ruleAt p.second m.first.first a
  have ty : Seq test (iff (mem 6 3) (lower 6)) := r.inst 6 (by decide)
  have tx := r.spec.first.mp xa
  apply ty.second.mp
  apply Seq.obtainEx tx _ (fresh (by decide)) (by decide)
  have v : Seq (before H 13::test) (before H 13) := Seq.top
  have j := Seq.dne (m.second.spec.weak.mp v.first)
  have sj : Seq (before H 13::test) (imp (edge H 2 13) (levelTransitive 13)) :=
    j.inst 13 (by decide)
  apply Seq.obtainEx v.second _ (fresh (by decide)) (by decide)
  let Δ := entry H 13 :: before H 13 :: test
  have w : Seq Δ (entry H 13) := Seq.top
  have sy : Seq Δ (imp (mem 6 13) (sub 6 13)) :=
    (sj.weak.mp w.first).inst 6 (by decide)
  have xy : Seq Δ (imp (mem 6 15) (mem 6 13)) := w.second.inst 6 (by decide)
  have u := sy.mp (xy.mp yx.weak.weak)
  exact Seq.witness 2 (Seq.pair v.first.weak (Seq.witness 13 (Seq.pair w.first u)))

private def pointGood : Seq point (levelTransitive 3) := by
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  have t := Seq.gen 6 inner.intro (fresh (by decide))
  have u : Seq (mem 15 3::point) (imp (mem 16 15) (mem 16 3)) := t.inst 16 (by decide)
  exact Seq.gen 16 u (fresh (by decide))

private def noFirst : Seq [hypotheses] (all 1 (neg first)) := by
  have g : Seq [first,hypotheses] (good 1) := Seq.gen 3 pointGood.intro (fresh (by decide))
  have k : Seq [first,hypotheses] first := Seq.top
  exact Seq.gen 1 (Seq.deny g k.first.second) (fresh (by decide))

private def inhabitedD := ex 0 (conj (mem 0 D) bad)

/-- Substitute the actual domain D for the generic domain of separation. -/
private def noBad : Seq [hypotheses] (neg inhabitedD) := by
  let s := all bad.domain (imp (transitive bad.domain) (imp bad.inhabited bad.firstIn))
  have t : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof bad names)
  have u : Seq [hypotheses] (imp (transitive D) (imp inhabitedD (ex 1 first))) :=
    (Seq.mp.liftTree t).inst D (by decide)
  have p : Seq [hypotheses] hypotheses := Seq.top
  exact Seq.deny noFirst.weak ((u.mp p.first).weak.mp Seq.top)

private def goodHere : Seq [hypotheses] allGood := by
  have g : Seq [hypotheses] (all 0 (imp (mem 0 D) (good 0))) := by
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    have fail : Seq [bad,mem 0 D,hypotheses] inhabitedD :=
      Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)
    exact Seq.raa fail noBad.weak.weak
  have u : Seq [hypotheses] (imp (mem 1 D) (good 1)) := g.inst 1 (by decide)
  exact Seq.gen 1 u (fresh (by decide))

def transitivity : Tree (closed (imp hypotheses allGood)) := Tree.bindAll goodHere.intro.proof


/-- Slots 1 and 2 are the indices i and j. Slots 3 and 5 are the
values A at i and B at j. -/
def along (q : Formula) :=
  all 1 (imp (mem 1 D) (all 3 (imp (edge H 1 3)
    (all 2 (imp (mem 2 1) (all 5 (imp (edge H 2 5) q)))))))

def covers := all 15 (imp (sub 15 5) (mem 15 3))
def conclusion := along (conj (mem 5 3) (sub 5 3))
def sentence := closed (imp hypotheses conclusion)

private def slots (p : Formula) :=
  [edge H 2 5,mem 2 1,edge H 1 3,mem 1 D,p]

/-- A direct consequence of the defining recursion, before applying
foundation. No transitivity is needed for this direction. -/
private def includeSubsets : Seq [rankRule H 3 13] (along covers) := by
  apply Seq.gen 1 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 3 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 2 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  let Δ := slots (rankRule H 3 13)
  have b : Seq Δ (edge H 2 5) := Seq.top
  have j : Seq Δ (mem 2 1) := Seq.top.weak
  have a : Seq Δ (edge H 1 3) := Seq.top.weak.weak
  have i : Seq Δ (mem 1 D) := Seq.top.weak.weak.weak
  have r : Seq Δ (rankRule H 3 13) := Seq.top.weak.weak.weak.weak
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.intro
  apply (ruleAt r i a).spec.second.weak.mp
  apply Seq.witness 2
  apply Seq.pair j.weak
  have e : Seq (sub 15 5::Δ) (entry H 5) := Seq.pair b.weak Seq.top
  have n : Seq (all 13 (neg (entry H 13))::sub 15 5::Δ) (all 13 (neg (entry H 13))) := Seq.top
  exact Seq.deny e.weak (n.inst 5 (by decide))

/-- The entire power set of the lower level is contained in the upper
level. This statement uses the subset test and no power-set abbreviation. -/
def powerInclusion : Tree (closed (imp (rankRule H 3 13) (along covers))) :=
  Tree.bindAll includeSubsets.intro.proof

private def values : Seq (slots hypotheses) (conj (mem 5 3) (sub 5 3)) := by
  let Δ := slots hypotheses
  have b : Seq Δ (edge H 2 5) := Seq.top
  have j : Seq Δ (mem 2 1) := Seq.top.weak
  have a : Seq Δ (edge H 1 3) := Seq.top.weak.weak
  have i : Seq Δ (mem 1 D) := Seq.top.weak.weak.weak
  have p : Seq Δ hypotheses := Seq.top.weak.weak.weak.weak
  have g : Seq Δ allGood := goodHere.weak.weak.weak.weak
  have cover : Seq Δ (along covers) :=
    (Seq.mp.liftTree includeSubsets.intro.proof).mp p.second
  have t := ((((cover.spec.mp i).spec.mp a).spec.mp j).spec.mp b)
  have s : Seq Δ (imp (sub 5 5) (mem 5 3)) := t.inst 5 (by decide)
  have refl : Seq Δ (sub 5 5) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have ba := s.mp refl
  have u : Seq Δ (imp (mem 5 3) (sub 5 3)) :=
    ((g.spec.mp i).spec.mp a).inst 5 (by decide)
  exact Seq.pair ba (u.mp ba)

/-- Open version for composition by modus ponens. -/
def openProof : Tree (imp hypotheses conclusion) := by
  have d : Seq [hypotheses] conclusion := by
    apply Seq.gen 1 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 3 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 2 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 5 _ (fresh (by decide))
    exact values.intro
  exact d.intro.proof

/-- Both membership and inclusion at every pair of realized levels
whose indices are related by membership. -/
def rankStep : Tree sentence := Tree.bindAll openProof

end LTF.C.Hilbert.RankStep
