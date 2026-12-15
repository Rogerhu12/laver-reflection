import LTF.RULES.RankTailFiniteCut
import LTF.RULES.RankTailGen
import LTF.RULES.RankTailAtomicReading
import LTF.RULES.RankTailProtectedPatch
import LTF.RULES.RawFreeCases

/-! A protected raise can invalidate an earlier lower demand.
Both parent rows below are genuine strict-tail mask assertions at every
challenge. The original reading has actual atomic values and retains
both parents; the protected raise retains them as well. Nevertheless,
repairing the second consequent makes the first consequent false.
This is not a counterexample to joint completion: it rules out an
invariant which retains only the source signs and forgets old demands. -/
namespace LTF.RULES.RankTail.DemandRegression
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]

def truth : M := atom 0 (num 0) (num 0)
def leftHead : M := atom 4 (num 2) truth
def rightHead : M := atom 4 (num 1) truth
def firstParent : M := atom 4 (num 1) (atom 3 leftHead truth)
def secondParent : M := atom 4 (num 2) (atom 3 (atom 3 leftHead leftHead) truth)
def firstGoal : M := atom 3 leftHead rightHead
def secondGoal : M := atom 3 (atom 3 leftHead leftHead) leftHead

private theorem truthWF : WF (truth (M := M)) :=
  RawTree.wfEqIntro (num 0) (num 0)

private theorem leftWF : WF (leftHead (M := M)) :=
  RawTree.wfAllIntro (num 2) truthWF

theorem firstClause : FiniteCut.Clause (firstParent (M := M)) firstGoal := by
  have different : (num 1 : M) ≠ num 0 := by
    intro equal
    have bad : (1 : Nat) = 0 := num_inj.mp equal
    cases bad
  exact .inr (.inl ⟨num 1,leftHead,truth,rfl,rfl,leftWF,truthWF,
    RawTree.absentAllIntro (num 2) (RawTree.absentEqIntro different different)⟩)

theorem secondClause : FiniteCut.Clause (secondParent (M := M)) secondGoal :=
  .inr (.inl ⟨num 2,atom 3 leftHead leftHead,truth,rfl,rfl,
    RawTree.wfImpIntro leftWF leftWF,truthWF,
    RawTree.absentImpIntro (RawTree.absentAllBound (num 2) truth)
      (RawTree.absentAllBound (num 2) truth)⟩)

private theorem bodyTrue (a p s e : M) :
    LocalForces p s (atom 3 a truth) e True := by
  intro t table
  have top := lt_succ_self (atom 3 a (truth (M := M)))
  have right := lt_trans (Choice.rightSmall 3 a (truth (M := M))) top
  have refl : bit t (truth (M := M)) :=
    table.logical (LA2.Checker.Cases.refl (num 0)) right
  exact iff_of_true (((table.1.1 _ top a).2 truth rfl).mpr (fun _ => refl)) trivial

private theorem parentRow (h b p i a e : M) (formed : WF a) :
    Row h b p (num 0) (atom 4 i (atom 3 a truth)) e := by
  refine ⟨RawTree.wfAllIntro i (RawTree.wfImpIntro formed truthWF),
    ⟨i,atom 3 a truth,.inr (.inr rfl)⟩,?_,?_⟩
  · intro j k x y _ _
    constructor
    · intro equal
      have bad : (4 : Nat) = 0 := num_inj.mp (pair_inj equal).1
      cases bad
    · intro equal
      have bad : (4 : Nat) = 1 := num_inj.mp (pair_inj equal).1
      cases bad
  · intro j body r equal _
    have sameBinder : i = j := (pair_inj (pair_inj equal).2).1
    have sameBody : atom 3 a truth = body :=
      (pair_inj (pair_inj (pair_inj equal).2).2).1
    subst j body
    constructor
    · intro _ x _ _
      obtain ⟨f,next⟩ := Choice.nextExists e i x
      obtain ⟨u,left⟩ := RankSlice.clip p r
      obtain ⟨v,right⟩ := RankSlice.clip (num 0) r
      exact ⟨f,next,u,v,left,right,bodyTrue a u v f⟩
    · intro hit
      exact (not_lt_zero _ (Names.bit_lt hit)).elim

private theorem sources (h : M) :
    ∃ p, (∀ c e, mark p c e ↔
      (c = firstParent ∨ c = secondParent) ∧ e = num 0) ∧
      ∀ b, Mask h b p (num 0) := by
  obtain ⟨u,one⟩ := Diagonal.singleton (firstParent (M := M)) (num 0)
  obtain ⟨v,two⟩ := Diagonal.singleton (secondParent (M := M)) (num 0)
  obtain ⟨p,joined⟩ := Join.combine u v
  have records (c e : M) : mark p c e ↔
      (c = firstParent ∨ c = secondParent) ∧ e = num 0 := by
    constructor
    · intro hit
      rcases (joined c e).mp hit with first | second
      · obtain ⟨code,env⟩ := (one c e).mp first
        exact ⟨.inl code,env⟩
      · obtain ⟨code,env⟩ := (two c e).mp second
        exact ⟨.inr code,env⟩
    · rintro ⟨first | second,env⟩
      · exact (joined c e).mpr (.inl ((one c e).mpr ⟨first,env⟩))
      · exact (joined c e).mpr (.inr ((two c e).mpr ⟨second,env⟩))
  refine ⟨p,records,?_⟩
  intro b c e hit
  rcases hit with yes | no
  · obtain ⟨same | same,atZero⟩ := (records c e).mp yes
    · subst c e
      exact parentRow h b p (num 1) leftHead (num 0) leftWF
    · subst c e
      exact parentRow h b p (num 2) (atom 3 leftHead leftHead) (num 0)
        (RawTree.wfImpIntro leftWF leftWF)
  · exact (not_lt_zero _ (Names.bit_lt no)).elim

private theorem twoBits (a b : M) :
    ∃ z, ∀ key, bit z key ↔ key = a ∨ key = b := by
  have defined : Definable (fun key : M => key = a ∨ key = b) := by
    unfold Definable
    exact dp_or (dp_eq (dt_var 0) (dt_const a)) (dp_eq (dt_var 0) (dt_const b))
  obtain ⟨z,bits,_⟩ := Names.code_of defined (S (add a b)) (by
    rintro key (equal | equal)
    · subst key
      exact lt_succ.mpr (le_add_right a b)
    · subst key
      exact lt_succ.mpr (le_add_left a b))
  exact ⟨z,bits⟩

private theorem differentBodies {i j a b e f key other : M}
    (left : Key.Graph (num 0) e (atom 4 i truth) key)
    (right : Key.Graph (num 0) f (atom 4 j (atom 3 a b)) other) : key ≠ other := by
  obtain ⟨scope,body,rfl,_,first⟩ := left.all
  obtain ⟨otherScope,otherBody,rfl,_,second⟩ := right.all
  obtain ⟨x,y,rfl,_,_⟩ := first.eq
  obtain ⟨q,t,rfl,_,_⟩ := second.imp
  intro equal
  have bodyEqual : atom 0 x y = atom 3 q t :=
    (pair_inj (pair_inj (pair_inj equal).2).2).1
  have bad : (0 : Nat) = 3 := num_inj.mp (pair_inj bodyEqual).1
  cases bad

private theorem differentHeads {e f key other : M}
    (left : Key.Graph (num 0) e leftHead key)
    (right : Key.Graph (num 0) f rightHead other) : key ≠ other := by
  obtain ⟨scope,body,rfl,_,_⟩ := left.all
  obtain ⟨otherScope,otherBody,rfl,_,_⟩ := right.all
  intro equal
  have names : Key.boundKey (num 2 : M) = Key.boundKey (num 1) :=
    (pair_inj (pair_inj equal).2).1
  have bad : (2 : Nat) = 1 := num_inj.mp (Key.bound_inj names)
  cases bad

private theorem unmarked {z first second i body e key : M}
    (bits : ∀ k, bit z k ↔ k = first ∨ k = second)
    (graph : Key.Graph (num 0) e (atom 4 i body) key)
    (notFirst : key ≠ first) (notSecond : key ≠ second) :
    ¬ Read (Coded.Terminal z) (atom 4 i body) e := by
  intro yes
  rcases (Coded.readLeaf ⟨i,body,.inr (.inr rfl)⟩ graph).mp yes with
    atomic | ⟨_,hit⟩
  · exact Coded.atomicNotUniversal atomic (Truncate.universalKey graph)
  · exact ((bits key).mp hit).elim notFirst notSecond

private theorem firstAbove {r q : M}
    (rank : Degree leftHead r) (parent : Degree firstParent q) : lt r q := by
  obtain ⟨bodyRank,body⟩ := KeyDegree.total (atom 3 (leftHead (M := M)) truth)
  obtain ⟨left,right,first,_,lower,_⟩ := KeyDegree.implication body
  have same : left = r := KeyDegree.unique first rank
  exact lt_trans (same ▸ lower)
    (KeyDegree.forallBody (RawTree.wfImpIntro leftWF truthWF) parent body)

/-- All original positive marks remain true across this actual
protected patch, but an old distribution consequent is destroyed. -/
theorem flip (h : M) :
    ∃ p z chosen r q,
      Degree (leftHead (M := M)) r ∧ Degree (firstParent (M := M)) q ∧ lt r q ∧
      Key.Graph (num 0) (num 0) (leftHead (M := M)) chosen ∧
      (∀ b, Mask h b p (num 0)) ∧
      (∀ c e, mark p c e ↔
        (c = firstParent ∨ c = secondParent) ∧ e = num 0) ∧
      (∀ c e, mark p c e →
        Read (Coded.Terminal z) c e ∧
        Read (Patch.Protected.Terminal (Coded.Terminal z) h p r chosen) c e) ∧
      Read (Coded.Terminal z) firstGoal (num 0) ∧
      ¬ Read (Coded.Terminal z) secondGoal (num 0) ∧
      ¬ Read (Patch.Protected.Terminal (Coded.Terminal z) h p r chosen)
        firstGoal (num 0) ∧
      Read (Patch.Protected.Terminal (Coded.Terminal z) h p r chosen)
        secondGoal (num 0) := by
  obtain ⟨p,records,masks⟩ := sources h
  obtain ⟨firstKey,firstGraph⟩ := Key.total (num 0) (firstParent (M := M)) (num 0)
  obtain ⟨secondKey,secondGraph⟩ := Key.total (num 0) (secondParent (M := M)) (num 0)
  obtain ⟨chosen,chosenGraph⟩ := Key.total (num 0) (leftHead (M := M)) (num 0)
  obtain ⟨other,otherGraph⟩ := Key.total (num 0) (rightHead (M := M)) (num 0)
  obtain ⟨z,bits⟩ := twoBits firstKey secondKey
  obtain ⟨r,rank⟩ := KeyDegree.total (leftHead (M := M))
  obtain ⟨q,parentRank⟩ := KeyDegree.total (firstParent (M := M))
  have predicate := Coded.terminalDefined z
  have oldLeft : ¬ Read (Coded.Terminal z) leftHead (num 0) :=
    unmarked bits chosenGraph (differentBodies chosenGraph firstGraph)
      (differentBodies chosenGraph secondGraph)
  have oldRight : ¬ Read (Coded.Terminal z) rightHead (num 0) :=
    unmarked bits otherGraph (differentBodies otherGraph firstGraph)
      (differentBodies otherGraph secondGraph)
  have oldFirst : Read (Coded.Terminal z) firstParent (num 0) :=
    (Coded.readLeaf ⟨num 1,atom 3 leftHead truth,.inr (.inr rfl)⟩ firstGraph).mpr
      (.inr ⟨Truncate.universalKey firstGraph,(bits firstKey).mpr (.inl rfl)⟩)
  have oldSecond : Read (Coded.Terminal z) secondParent (num 0) :=
    (Coded.readLeaf ⟨num 2,atom 3 (atom 3 leftHead leftHead) truth,
      .inr (.inr rfl)⟩ secondGraph).mpr
      (.inr ⟨Truncate.universalKey secondGraph,(bits secondKey).mpr (.inr rfl)⟩)
  have firstHit : mark p (firstParent (M := M)) (num 0) :=
    (records _ _).mpr ⟨.inl rfl,rfl⟩
  have secondHit : mark p (secondParent (M := M)) (num 0) :=
    (records _ _).mpr ⟨.inr rfl,rfl⟩
  have admitted : Assignment.Admissible (names h) (num 0) :=
    Assignment.admissibleNil (Assignment.defaultDomain h)
  let Q := Patch.Protected.Terminal (Coded.Terminal z) h p r chosen
  have newPredicate : Definable Q :=
    Patch.Protected.terminalDefined predicate h p r chosen
  have newFirst : Read Q firstParent (num 0) :=
    Patch.Protected.positiveKept predicate firstHit
      (RawTree.wfAllIntro (num 1) (RawTree.wfImpIntro leftWF truthWF))
      ⟨num 1,atom 3 leftHead truth,.inr (.inr rfl)⟩ admitted oldFirst
  have newSecond : Read Q secondParent (num 0) :=
    Patch.Protected.positiveKept predicate secondHit
      (RawTree.wfAllIntro (num 2)
        (RawTree.wfImpIntro (RawTree.wfImpIntro leftWF leftWF) truthWF))
      ⟨num 2,atom 3 (atom 3 leftHead leftHead) truth,.inr (.inr rfl)⟩
      admitted oldSecond
  have newLeft : Read Q leftHead (num 0) :=
    (Patch.Protected.head predicate truthWF chosenGraph rank).mpr (.inr rfl)
  have newRight : ¬ Read Q rightHead (num 0) := by
    obtain ⟨otherRank,otherDegree⟩ := KeyDegree.total (rightHead (M := M))
    intro yes
    rcases (Patch.Protected.head predicate truthWF otherGraph otherDegree).mp yes with
      ⟨before,_⟩ | equal
    · exact oldRight before
    · exact differentHeads chosenGraph otherGraph equal.symm
  have beforeFirst : Read (Coded.Terminal z) firstGoal (num 0) :=
    (Patch.implication predicate leftHead rightHead (num 0)).mpr
      (fun yes => (oldLeft yes).elim)
  have beforeSecond : ¬ Read (Coded.Terminal z) secondGoal (num 0) := by
    intro yes
    have identity : Read (Coded.Terminal z) (atom 3 leftHead leftHead) (num 0) :=
      (Patch.implication predicate leftHead leftHead (num 0)).mpr id
    exact oldLeft ((Patch.implication predicate
      (atom 3 leftHead leftHead) leftHead (num 0)).mp yes identity)
  have afterFirst : ¬ Read Q firstGoal (num 0) := by
    intro yes
    exact newRight ((Patch.implication newPredicate leftHead rightHead (num 0)).mp yes newLeft)
  have afterSecond : Read Q secondGoal (num 0) :=
    (Patch.implication newPredicate (atom 3 leftHead leftHead) leftHead (num 0)).mpr
      (fun _ => newLeft)
  refine ⟨p,z,chosen,r,q,rank,parentRank,firstAbove rank parentRank,chosenGraph,
    masks,records,?_,beforeFirst,beforeSecond,afterFirst,afterSecond⟩
  intro c e hit
  obtain ⟨same | same,atZero⟩ := (records c e).mp hit
  · subst c e
    exact ⟨oldFirst,newFirst⟩
  · subst c e
    exact ⟨oldSecond,newSecond⟩

#print axioms firstClause
#print axioms secondClause
#print axioms flip
end LTF.RULES.RankTail.DemandRegression
