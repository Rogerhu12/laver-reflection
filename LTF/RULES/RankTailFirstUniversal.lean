import LTF.RULES.RankTailJoint
import LTF.RULES.RankTailFirstBinder
import LTF.RULES.NormShape

/-! The least possible normalized degree of a well-formed universal
is 8240, attained by forall 0 (0 = 0). The proof uses the actual raw
checker and normalization graph, including arbitrary internal codes.
Consequently every strict support below this degree is atomic. -/
namespace LTF.RULES.RankTail.FirstUniversal
open Laver.Arith (Term)
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h b p s c e r i a : M}

private theorem pairMono {a b c d : M} (first : le a c) (second : le b d) :
    le (pair a b) (pair c d) := by
  unfold pair
  exact le_trans
    (mul_le_mul_right (pow_le_pow_two first)
      (add (mul (num 2) b) (num 1)))
    (mul_le_mul_left
      (add_le_add_right (mul_le_mul_left second (num 2)) (num 1))
      (pow (num 2) c))

private theorem atomMono (tag : Nat) {a b c d : M}
    (first : le a c) (second : le b d) :
    le (atom tag a b) (atom tag c d) :=
  pairMono (le_refl (num tag))
    (pairMono first (pairMono second (le_refl (num 0))))

private theorem equalityNumber :
    atom 0 (num 0) (num 0) = (num 7 : M) :=
  sound (A.Outer.norm (Choice.atomT 0 (.num 0) (.num 0) : Term 0)) Fin.elim0

private theorem negativeNumber : negCode (num 0 : M) = num 12 :=
  sound (A.Outer.norm (Choice.negativeT (.num 0) : Term 0)) Fin.elim0

private theorem universalNumber : atom 4 (num 0) (num 7) = (num 8240 : M) :=
  sound (A.Outer.norm (Choice.atomT 4 (.num 0) (.num 7) : Term 0)) Fin.elim0

private theorem atomMinimum (tag : Nat) (a b : M) :
    le (num 7) (atom tag a b) := by
  have bound : le (atom 0 (num 0) (num 0) : M) (atom tag a b) :=
    pairMono (zero_le (num tag))
      (pairMono (zero_le a) (pairMono (zero_le b) (le_refl (num 0))))
  rwa [equalityNumber] at bound

/-- No external recursion on standard formulas is used. -/
theorem codeMinimum (formed : WF c) : le (num 7) c := by
  obtain ⟨a,b,shape⟩ := RawTree.wfCases formed
  rcases shape with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atomMinimum 0 a b
  · exact atomMinimum 1 a b
  · have bound : le (negCode (num 0 : M)) (negCode a) :=
      pairMono (le_refl (num 2)) (pairMono (zero_le a) (le_refl (num 0)))
    rw [negativeNumber] at bound
    exact le_trans (.inl (num_lt.mpr (by decide : 7 < 12))) bound
  · exact atomMinimum 3 a b
  · exact atomMinimum 4 a b

theorem universalMinimum (formed : WF a) (degree : Degree (atom 4 i a) r) :
    le (num 8240) r := by
  obtain ⟨scope,body,rfl,_,child⟩ := Norm.Graph.all degree
  have lower := atomMono 4 (zero_le i) (codeMinimum (NormImages.formed formed child))
  rwa [universalNumber] at lower

def root : M := atom 4 (num 0) (atom 0 (num 0) (num 0))

theorem rootWF : WF (root (M := M)) :=
  RawTree.wfAllIntro (num 0) (RawTree.wfEqIntro (num 0) (num 0))

private theorem firstZero (scope env : M) :
    Aliases.First scope env (num 0) (num 0) :=
  ⟨.inl rfl,fun j below => (not_lt_zero j below).elim⟩

theorem rootDegree : Degree (root (M := M)) (num 8240) := by
  obtain ⟨r,degree⟩ := KeyDegree.total (root (M := M))
  obtain ⟨scope,body,outer,_,inner⟩ := Norm.Graph.all degree
  obtain ⟨x,y,output,left,right⟩ := inner.eq
  have atZero : x = (num 0 : M) := Aliases.unique left (firstZero scope (num 0))
  have alsoZero : y = (num 0 : M) := Aliases.unique right (firstZero scope (num 0))
  have bodyNumber : body = (num 7 : M) := by
    rw [output,atZero,alsoZero]
    exact equalityNumber
  have same : r = (num 8240 : M) := by
    rw [outer,bodyNumber]
    exact universalNumber
  exact same ▸ degree

theorem atomicClosed (source : Mask h b p s)
    (closed : RankPersistent.Closed (num 8240) p s) : AtomicSupport p s := by
  intro c e hit
  obtain ⟨i,a,equal | equal | equal⟩ := source.leaf hit
  · exact ⟨i,a,.inl equal⟩
  · exact ⟨i,a,.inr equal⟩
  · obtain ⟨formed,r,degree,small⟩ := closed c e hit
    have wfBody := NormImages.wfAll (equal ▸ formed)
    have lower := universalMinimum wfBody (equal ▸ degree)
    exact (not_lt_of_le lower small).elim

/-- The proved joint base covers every internal rank through 8240.
This does not assert the general joint induction step. -/
theorem joint (small : le r (num 8240)) : Joint h r := by
  intro p s live cut
  obtain ⟨u,v,source,keep,closed⟩ := live (num 0)
  have atoms := atomicClosed source (fun c e hit => (closed c e hit).mono small)
  obtain ⟨t,table⟩ := atomicJoint source atoms cut
  exact ⟨t,table.pull keep⟩

/-- A negative assertion of this concrete universal cannot be
hidden in an otherwise higher-degree mask. Its own strict slice is
atomic and has an actual checked completion. -/
theorem noNegative (source : Mask h b p s)
    (typed : Assignment.Admissible (names h) e) :
    ¬ mark s (root (M := M)) e := by
  intro negative
  obtain ⟨u,left⟩ := RankSlice.clip p (num 8240)
  obtain ⟨v,right⟩ := RankSlice.clip s (num 8240)
  have atoms := atomicClosed (source.clip left right)
    (RankPersistent.closed left right)
  have row := source (root (M := M)) e (.inr negative)
  obtain ⟨value,domain,_,updated,next,bad⟩ :=
    (row.2.2.2 (num 0) (atom 0 (num 0) (num 0)) (num 8240) rfl rootDegree).2 negative
  obtain ⟨t,table⟩ := atomicComplete (source.clip left right) atoms
    (Assignment.preserves typed domain next.1)
    (S (atom 0 (num 0 : M) (num 0)))
  have yes := table.logical (LA2.Checker.Cases.refl (num 0)) (lt_succ_self _)
  exact (bad.onSlice left right t table).mp yes

theorem Live.noNegative (source : Live h p s)
    (typed : Assignment.Admissible (names h) e) :
    ¬ mark s (root (M := M)) e := by
  intro negative
  obtain ⟨u,v,mask,keep⟩ := source (num 0)
  exact FirstUniversal.noNegative mask typed (keep.2 _ _ negative)

#print axioms universalMinimum
#print axioms rootDegree
#print axioms joint
#print axioms noNegative
end LTF.RULES.RankTail.FirstUniversal
