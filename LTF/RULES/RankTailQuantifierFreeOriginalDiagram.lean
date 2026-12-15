import LTF.RULES.RankTailQuantifierFreeOriginal
import LTF.RULES.RankTailQuantifierFreeNegativeBatch
import LTF.RULES.LiveFinite
import LTF.RULES.RankTailArchive

/-! The finite QF-universal diagram is also a genuine seed of the
unchanged original interpretation. Original signed finite collection
produces literal leaf marks in one persistent support; restriction
then returns exactly the finite diagram itself. Its actual joint
completion therefore follows from the proved oldJoint theorem,
without a new-rank Joint hypothesis. -/
namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
variable {M : Type} [Ops M] [IsPA M]
variable {h r cut p s : M}

theorem TruePrefix.original (records : TruePrefix h r cut p) :
    Stable.Live (names h) (chart selector) p (num 0) := by
  apply Stable.Finite.marked
  · intro c e hit
    rcases hit with yes | no
    · obtain ⟨_,_,i,body,shape,_,_⟩ := (records c e).mp yes
      exact ⟨i,body,.inr (.inr shape)⟩
    · exact (not_lt_zero _ (Names.bit_lt no)).elim
  · intro c e yes
    obtain ⟨_,_,i,body,shape,qf,values⟩ := (records c e).mp yes
    subst c
    exact (Original.universalPositive_iff qf).mpr values
  · intro c e no
    exact (not_lt_zero _ (Names.bit_lt no)).elim

theorem FalsePrefix.original (records : FalsePrefix r cut s) :
    Stable.Live (names (num 0)) (chart selector) (num 0) s := by
  apply Stable.Finite.marked
  · intro c e hit
    rcases hit with yes | no
    · exact (not_lt_zero _ (Names.bit_lt yes)).elim
    · obtain ⟨_,_,_,i,body,shape,_,_⟩ := (records c e).mp no
      exact ⟨i,body,.inr (.inr shape)⟩
  · intro c e yes
    exact (not_lt_zero _ (Names.bit_lt yes)).elim
  · intro c e no
    obtain ⟨_,_,typed,i,body,shape,qf,denied⟩ := (records c e).mp no
    subst c
    exact (Original.universalNegativeAtZero_iff qf typed).mpr denied

/-- Both original signs are collected before their persistent
supports are merged. No new-mask Live premise is passed as old Live. -/
theorem SignedPrefix.original (records : SignedPrefix r cut p s) :
    Stable.Live (names (num 0)) (chart selector) p s := by
  have positive : Stable.Live (names (num 0)) (chart selector) p (num 0) :=
    records.1.original
  have negative : Stable.Live (names (num 0)) (chart selector) (num 0) s :=
    records.2.original
  obtain ⟨u,v,live,left,right⟩ := positive.merge negative
  exact live.mono ⟨left.1,right.2⟩

theorem SignedPrefix.formed (records : SignedPrefix r cut p s) :
    ∀ c e, mark p c e ∨ mark s c e → LTF.LA2.Checker.WF c := by
  intro c e hit
  rcases hit with yes | no
  · exact (((records.1 c e).mp yes).2.1).1
  · exact (((records.2 c e).mp no).2.1).1

/-- This is the existing original-Live completion, with its premise
actually proved for the full finite signed diagram. -/
theorem SignedPrefix.oldJoint (records : SignedPrefix r cut p s) (queries : M) :
    ∃ table, GlobalFiniteTable (num 0) p s queries table :=
  _root_.LTF.RULES.RankTail.oldJoint records.original records.formed queries

/-- One actual table has every checked local law, key coherence,
and the full-domain QF-universal value at every covered admitted
point. No separately chosen table is used to interpret a sign. -/
theorem SignedPrefix.actualTable (records : SignedPrefix r cut p s) :
    ∃ table, GlobalFiniteTable (num 0) p s cut table ∧
      ∀ i body env,
        RankSlice.Family r (atom 4 i body) → Form body →
        Assignment.Admissible (names (num 0)) env →
        lt (pair (atom 4 i body) env) cut →
        (mark table (atom 4 i body) env ↔ AllValues (num 0) i body env) := by
  obtain ⟨table,joint⟩ := records.oldJoint cut
  exact ⟨table,joint,fun _ _ _ member qf typed point =>
    records.covers.read joint member qf typed point⟩

theorem completeOriginalDiagram (r cut : M) :
    ∃ p s, lt p (pow (num 2) cut) ∧ lt s (pow (num 2) cut) ∧
      SignedPrefix r cut p s ∧
      Stable.Live (names (num 0)) (chart selector) p s ∧
      ∀ queries, ∃ table, GlobalFiniteTable (num 0) p s queries table := by
  obtain ⟨p,s,smallP,smallS,records⟩ := collectSigns r cut
  exact ⟨p,s,smallP,smallS,records,records.original,records.oldJoint⟩

#print axioms TruePrefix.original
#print axioms FalsePrefix.original
#print axioms SignedPrefix.original
#print axioms SignedPrefix.oldJoint
#print axioms SignedPrefix.actualTable
#print axioms completeOriginalDiagram
end LTF.RULES.RankTail.QuantifierFree
