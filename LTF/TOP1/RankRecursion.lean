import LTF.H6.RankTest
import LTF.H6.Joint
import LTF.G.Ranks

/-! T1-R: the actual rank recursion, with one common history.
The power and limit clauses are consequences of the original full
ambient subset quantifier, not replacements for that quantifier.
Restriction retains the original rows and their values. -/
namespace LTF.TOP1
open LTF.B.ArithGraph (Entry Pair)
open LTF.H6.Rank (Rule Stage SubsetOf)
open LTF.H6.FiniteGraph (FunctionOn)
variable {α : Type} {r : α → α → Prop} {H i j A B : α}

theorem monotone
    (rules : ∀ k C, Entry r H k C → Rule r H k C)
    (ei : Entry r H i A) (ej : Entry r H j B)
    (ij : r i j) (closed : G.Closed r j) :
    SubsetOf r A B := by
  intro x hx
  obtain ⟨k,C,ki,ec,s⟩ := (rules i A ei x).mp hx
  exact (rules j B ej x).mpr ⟨k,C,closed i ij k ki,ec,s⟩

/-- The successor row is the power set in the full ambient relation. -/
theorem successorPower
    (rules : ∀ k C, Entry r H k C → Rule r H k C)
    (unique : ∀ C, Entry r H i C → C = A)
    (ei : Entry r H i A) (ej : Entry r H j B)
    (succ : LTF.B.IsSucc r i j) (closed : G.Closed r i) :
    ∀ x, r x B ↔ SubsetOf r x A := by
  intro x
  constructor
  · intro hx
    obtain ⟨k,C,kj,ec,s⟩ := (rules j B ej x).mp hx
    rcases (succ k).mp kj with ki | e
    · exact fun z hz => monotone rules ec ei ki closed z (s z hz)
    · subst k
      rw [unique C ec] at s
      exact s
  · intro hx
    exact (rules j B ej x).mpr ⟨i,A,(succ i).mpr (.inr rfl),ei,hx⟩

/-- At a genuine limit, the same rule is the union of earlier rows.
No finite approximation to the subset test has been used. -/
theorem limitUnion
    (rules : ∀ k C, Entry r H k C → Rule r H k C)
    (last : Entry r H i A) (lim : G.Limit r i)
    (total : ∀ k, r k i → ∃ C, Entry r H k C) :
    ∀ x, r x A ↔ ∃ k C, r k i ∧ Entry r H k C ∧ r x C := by
  intro x
  constructor
  · intro hx
    obtain ⟨k,C,ki,ec,s⟩ := (rules i A last x).mp hx
    obtain ⟨l,li,kl⟩ := lim.2.2 k ki
    obtain ⟨D,ed⟩ := total l li
    exact ⟨l,D,li,ed,(rules l D ed x).mpr ⟨k,C,kl,ec,s⟩⟩
  · rintro ⟨k,C,ki,ec,hx⟩
    exact monotone rules ec last ki lim.1.1 x hx

/-- A literal cut of the ordered-pair row, not a separate choice of
stage values. The cut may be provided by the eventual common carrier. -/
def HistoryCut (r : α → α → Prop) (H D K : α) :=
  ∀ p, r p K ↔ r p H ∧ ∃ k C, r k D ∧ Pair r p k C

theorem cutEntry {D K k C : α} (cut : HistoryCut r H D K) :
    Entry r K k C ↔ Entry r H k C ∧ r k D := by
  constructor
  · rintro ⟨p,hp,hpair⟩
    obtain ⟨old,l,F,ld,q⟩ := (cut p).mp hp
    have eq := (G.op_unique (r := r) hpair q).1
    exact ⟨⟨p,old,hpair⟩,eq.symm ▸ ld⟩
  · rintro ⟨⟨p,hp,hpair⟩,kd⟩
    exact ⟨p,(cut p).mpr ⟨hp,k,C,kd,hpair⟩,hpair⟩

/-- Restrict a single larger rank history to the successor of an
earlier index. The original full subset rule is inherited verbatim. -/
theorem restrictHistory {D E K b : α}
    (graph : FunctionOn r H D)
    (rules : ∀ k C, Entry r H k C → Rule r H k C)
    (small : ∀ k, r k E → r k D)
    (closed : G.Closed r E)
    (succ : LTF.B.IsSucc r b E)
    (cut : HistoryCut r H E K) :
    ∃ V, Entry r H b V ∧ Stage r b V := by
  have be := (succ b).mpr (.inr rfl)
  obtain ⟨V,ev,_⟩ := graph.2 b (small b be)
  refine ⟨V,ev,E,K,succ,⟨?_,?_⟩,(cutEntry cut).mpr ⟨ev,be⟩,?_⟩
  · intro p hp
    exact ((cut p).mp hp).2
  · intro k ke
    obtain ⟨C,ec,uniq⟩ := graph.2 k (small k ke)
    exact ⟨C,(cutEntry cut).mpr ⟨ec,ke⟩,
      fun F ef => uniq F ((cutEntry cut).mp ef).1⟩
  · intro k C ec x
    obtain ⟨old,ke⟩ := (cutEntry cut).mp ec
    constructor
    · intro hx
      obtain ⟨l,F,lk,ef,s⟩ := (rules k C old x).mp hx
      exact ⟨l,F,lk,(cutEntry cut).mpr ⟨ef,closed k ke l lk⟩,s⟩
    · rintro ⟨l,F,lk,ef,s⟩
      exact (rules k C old x).mpr ⟨l,F,lk,((cutEntry cut).mp ef).1,s⟩

/-- Same history, same source and target: order follows from the
actual boundary edge, ordinal comparability and irreflexivity. -/
theorem orderFromBoundary
    (rules : ∀ k C, Entry r H k C → Rule r H k C)
    (ei : Entry r H i A) (ej : Entry r H j B)
    (unique : ∀ C, Entry r H i C → C = A)
    (cmp : i = j ∨ r i j ∨ r j i)
    (closed : G.Closed r i)
    (ir : ¬ r A A) (edge : r A B) : r i j := by
  rcases cmp with e | ij | ji
  · subst j
    exact (ir (unique B ej ▸ edge)).elim
  · exact ij
  · exact (ir (monotone rules ej ei ji closed A edge)).elim

#print axioms successorPower
#print axioms limitUnion
#print axioms restrictHistory
#print axioms orderFromBoundary
end LTF.TOP1

namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.H6

/-- Exact PA-level guard for the old common tuple. The first eight
fields and map are genuine, but they cannot be augmented with the
source rank on this interpretation, even inside a qualified trial. -/
theorem oldTuple {Γ : Context 14} (p : Proof Γ Shift.tuple) :
    Proof Γ (.and Batch.fields (.and (Top.functionGraph a)
      (.neg (Top.sourceRank a)))) := by
  have f := Joint.project p
  apply I.consequence
  intro N _ _ σ ctx
  have g := soundCtx f σ ctx
  have first := (sat_and ..).mp g
  have b := first.1
  have d := (sat_and ..).mp b
  have seed := (sat_and ..).mp (soundCtx p σ ctx)
  have w := (Batch.seedAt σ).mp seed.1
  exact (sat_and ..).mpr ⟨b,(sat_and ..).mpr
    ⟨(sat_and ..).mp first.2 |>.1,
      Rank.leftFailure σ d.1 (Batch.left w) (Batch.above w)⟩⟩

#print axioms oldTuple
end LTF.TOP1
