import LTF.RULES.RankTailQuantifierFreeWindowResponse

/-! A quantifier-free response extracted from the actual window
configuration produces a new genuine lower-rank universal source.
The proof reads the same actual atomic values, then applies the
already established internal all-value certificate construction.
No extension of the old Boolean prefix is asserted. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {c e : M}

/-- In an arbitrary definable reading with actual atoms, the
complete internally quantifier-free code has its actual value. -/
theorem readingValue (predicate : Definable P)
    (equality : Truncate.AtomicAt P e) (membership : MembershipAt P e)
    (member : Form c) : Truncate.Read P c e ↔ AtomicPrefix.Value c e := by
  let R := fun d : M => Form d →
    (Truncate.Read P d e ↔ AtomicPrefix.Value d e)
  have dp : Definable R := by
    unfold Definable R
    exact dp_imp (app₁ defined (dt_var 0))
      (dp_iff
        (app₂ (Truncate.defined predicate) (dt_var 0) (dt_const e))
        (app₂ AtomicPrefix.valueDefined (dt_var 0) (dt_const e)))
  suffices R c from this member
  apply strong_induction_on c dp
  intro d ih member
  obtain ⟨a,b,shape⟩ := RawTree.wfCases (formed member)
  rcases shape with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,wb⟩
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e a
    obtain ⟨y,right⟩ := Diagonal.existsLookup e b
    exact (equality a b x y left right).trans (Coded.equality (num 0) left right).symm
  · obtain ⟨x,left⟩ := Diagonal.existsLookup e a
    obtain ⟨y,right⟩ := Diagonal.existsLookup e b
    exact (membership a b x y left right).trans (Coded.membership (num 0) left right).symm
  · exact (Truncate.negation predicate a e).trans
      ((not_congr (ih a (Choice.negSmall a) (RankBoolean.negative member))).trans
        (Truncate.negation (Coded.terminalDefined (num 0)) a e).symm)
  · have children := RankBoolean.implication member
    exact (Truncate.implication predicate a b e).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) children.1)
        (ih b (Choice.rightSmall 3 a b) children.2)).trans
        (Truncate.implication (Coded.terminalDefined (num 0)) a b e).symm)
  · obtain ⟨_,degree,rank,small⟩ :=
      RankBoolean.leafFamily member ⟨a,b,.inr (.inr rfl)⟩
    exact (lt_irrefl (num 16)
      (lt_of_le_of_lt (universalDegreeLower rank) small)).elim

#print axioms readingValue
end LTF.RULES.RankTail.QuantifierFree

namespace LTF.RULES.RankTail.LocalObstruction.Window
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open KeyDegree (Degree)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {p s plan top bound z raised chosen b : M}

/-- The result is a real new positive support at strictly lower
degree than the source major. It also forces the complete canonical
distribution tail. The target degree may exceed the patch degree. -/
theorem First.quantifierFreeSourceAtZero
    {seed n start bottom i a d key : M}
    (first : First (edited (num 0) p plan top raised chosen z) (num 0) plan top)
    (candidate : Coded.Candidate (num 0) p s plan top bound z)
    (source : Mask (num 0) b p s)
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (within : le top n) (atBottom : Lookup plan (num 0) bottom) (large : le bottom b)
    (selected : Truncate.Universal chosen)
    (safe : ¬ Windows.Source (num 0) s plan top chosen)
    (wa : WF a) (quantifierFree : QuantifierFree.Form d) (fresh : Absent i a)
    (rank : Degree (atom 4 i (atom 3 a d)) first.degree)
    (rowPoint : lt (pair (DistGeneral.code i a d) first.env) first.window)
    (head : Key.Graph (num 0) first.env (atom 4 i (atom 3 a d)) key)
    (positive : Windows.Source (num 0) p plan top key)
    (condition : Truncate.Read (edited (num 0) p plan top raised chosen z) a first.env) :
    ∃ support, RankedLive (num 0) first.degree support (num 0) ∧
      mark support (atom 4 i d) first.env ∧
      LocalForces support (num 0) (atom 4 i d) first.env True ∧
      LocalForces support (num 0) (atom 3 a (atom 4 i d)) first.env True := by
  have predicate := WindowPatch.terminalDefined
    (Coded.terminalDefined z) (num 0) p plan top raised chosen
  have responses : ∀ value updated, names (num 0) value →
      Next first.env i value updated → AtomicPrefix.Value d updated := by
    intro value updated domain next
    have actual := first.quantifierFreeResponseAtZero candidate source built within
      atBottom large selected safe wa quantifierFree fresh rank rowPoint head positive
      condition domain next
    exact (QuantifierFree.readingValue predicate
      (WindowPatch.equality (Coded.terminalDefined z) selected (Coded.atomicAt z updated))
      (QuantifierFree.windowMembership selected) quantifierFree).mp actual
  obtain ⟨degree,targetRank⟩ := KeyDegree.total (atom 4 i d)
  obtain ⟨support,persistent,marked,forced⟩ :=
    QuantifierFree.universalFromValues quantifierFree targetRank responses
  have smaller : le (S degree) first.degree :=
    succ_le_of_lt (DistRank.targetBelow rank targetRank)
  have ranked : RankedLive (num 0) first.degree support (num 0) := by
    intro challenge
    obtain ⟨u,v,mask,keep,closed⟩ := persistent challenge
    exact ⟨u,v,mask,keep,fun c e hit => (closed c e hit).mono smaller⟩
  refine ⟨support,ranked,marked,forced,?_⟩
  intro table compatible
  have topCut := lt_succ_self (atom 3 a (atom 4 i d))
  have right := lt_trans (Choice.rightSmall 3 a (atom 4 i d)) topCut
  have yes := (compatible.1.2 (atom 4 i d) right).1 marked
  exact iff_of_true ((compatible.1.imp topCut).mpr (fun _ => yes)) trivial

#print axioms First.quantifierFreeSourceAtZero
end LTF.RULES.RankTail.LocalObstruction.Window
