import LTF.RULES.KeyTruthLeaves
import LTF.RULES.CodeMapCanonical

/-! The pulled table also satisfies the actual self-instantiation law.
Within the synchronized family a true universal has a genuine global
positive origin. Outside that family its bit is the original positive
mark, and the saturated source support supplies its body. -/
namespace LTF.RULES.KeyTruth
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open Key (Graph Inside)
variable {M : Type} [Ops M] [IsPA M]
variable {h r u E e p s cut w : M}

private theorem selfLaw
    (smaller : ∀ q, lt q r → Sound h q)
    (closed : SelfInner.SelfClosed p s e cut)
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (table : Free.Compatible p s cut e w)
    (reads : ∀ a d, lt a cut → Key.Family u r a → Graph u e a d →
      (bit w a ↔ Truth h u E d))
    (plain : ∀ a, lt a cut → ¬ Key.Family u r a → Free.Leaf a →
      (bit w a ↔ mark p a e)) :
    SelfExtension.Law cut w := by
  let P := fun q => lt q cut → ∀ i a, q = atom 4 i a → bit w q → bit w a
  have dp : Definable P := by
    unfold P atom bit pair S
    definable
  have every : ∀ q, P q := by
    intro q
    apply strong_induction_on q dp
    intro q ih low i a eq yes
    subst q
    by_cases family : Key.Family u r (atom 4 i a)
    · obtain ⟨d,graph⟩ := Key.total e (atom 4 i a) u
      have trueKey := (reads _ _ low family graph).mp yes
      obtain ⟨bodyKey,bodyGraph⟩ := Key.total e a u
      have trueBody := universalBody smaller family admitted same graph trueKey
        bodyKey bodyGraph
      obtain ⟨rank,measure,rankLow⟩ := family.body
      have bodyFamily : Key.Family u r a :=
        ⟨NormImages.wfAll family.1,rank,measure,.inl rankLow⟩
      exact (reads a bodyKey (lt_trans (Choice.rightSmall 4 i a) low)
        bodyFamily bodyGraph).mpr trueBody
    · have marked := (plain _ low family ⟨i,a,.inr (.inr rfl)⟩).mp yes
      have lowerLaw : SelfExtension.Law (S a) w := by
        intro j b small trueBody
        have below : lt (atom 4 j b) (atom 4 i a) :=
          lt_of_lt_of_le small (succ_le_of_lt (Choice.rightSmall 4 i a))
        exact ih (atom 4 j b) below (lt_trans below low) j b rfl trueBody
      have bodyTable : SelfInner.Compatible p s (S a) e w :=
        ⟨table.atCode (lt_trans (Choice.rightSmall 4 i a) low),lowerLaw⟩
      exact (closed i a low marked w bodyTable).mpr trivial
  exact fun i a low yes => every (atom 4 i a) low i a rfl yes

theorem closedTable
    (smaller : ∀ q, lt q r → Sound h q)
    (live : SelfInner.Live (names h) (chart selector) p s)
    (closed : SelfInner.SelfClosed p s e cut)
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e) :
    ∃ w, SelfInner.Compatible p s cut e w ∧
      ∀ a d, lt a cut → Key.Family u r a → Graph u e a d →
        (bit w a ↔ Truth h u E d) := by
  obtain ⟨k,bound⟩ := CodeMap.bounded (Key.defined u e) (Key.morphism u e) cut
  obtain ⟨t,target⟩ := BooleanValue.complete (originDef h u E) k
  have asserted (a d : M) (low : lt a cut) (family : Key.Family u r a)
      (leaf : Free.Leaf a) (graph : Graph u e a d) :
      (mark p a e → bit t d) ∧ (mark s a e → ¬ bit t d) := by
    constructor
    · intro hit
      exact (target.read (bound a d low graph)).mpr
        (positiveLeaf family.1 admitted same graph leaf
          (live.positive (SelfInner.byPositive hit)))
    · intro hit trueBit
      exact negativeLeaf smaller family admitted same graph leaf
        (live.negative (SelfInner.byNegative hit))
        ((target.read (bound a d low graph)).mp trueBit)
  obtain ⟨w,table,reads,plain⟩ := CodeMap.pullCanonical
    (Key.defined u e) (Key.familyDefined u r) (Key.morphism u e)
    (fun _ family => family.neg) (fun _ _ family => family.imp)
    (fun _ hit => live.leaf hit)
    (fun _ _ yes no => live.separate admitted yes no)
    (fun a d low _ graph => bound a d low graph) target.1 asserted
  have readTruth (a d : M) (low : lt a cut) (family : Key.Family u r a)
      (graph : Graph u e a d) : bit w a ↔ Truth h u E d :=
    (reads a d low family graph).trans (target.read (bound a d low graph))
  exact ⟨w,⟨table,selfLaw smaller closed admitted same table readTruth plain⟩,readTruth⟩

theorem compatible
    (smaller : ∀ q, lt q r → Sound h q)
    (live : SelfInner.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) e) (same : Inside u E e)
    (cut : M) :
    ∃ w, SelfInner.Compatible p s cut e w ∧
      ∀ a d, lt a cut → Key.Family u r a → Graph u e a d →
        (bit w a ↔ Truth h u E d) := by
  obtain ⟨p',s',large,keep,closed⟩ := SelfInner.selfSaturated live admitted cut
  obtain ⟨w,table,reads⟩ := closedTable smaller large closed admitted same
  exact ⟨w,table.pull keep,reads⟩

#print axioms closedTable
#print axioms compatible
end LTF.RULES.KeyTruth
