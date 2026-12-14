import LTF.RULES.RankTailActualMinimum

/-! The all-inner-false reflexive pattern does not realize a
lower invisible raise in the actual minimum construction.
A visible outer denial already makes a visible reflexive universal
false, and that inner universal responds in every actual atomic
family. Its degree therefore bounds the original minimum below. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS nodes k old historyCut current i j x c e degree : M}

/-- A genuine checked self rule and its Boolean negation law are
read from the same local table and the same stable prefix. -/
theorem prefixNegativeSelf
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (formed : WF c) (typed : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 4 i (negCode c)) e) historyCut)
    (yes : mark current (atom 4 i (negCode c)) e) :
    ¬ mark current c e := by
  obtain ⟨fresh,good,history⟩ := stable historyCut (le_refl historyCut)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  obtain ⟨row,checked,reads⟩ := table.1 (atom 4 i (negCode c)) e typed small
  have top := lt_succ_self (atom 4 i (negCode c))
  have bodySmall : lt (negCode c) (S (atom 4 i (negCode c))) :=
    lt_trans (Choice.rightSmall 4 i (negCode c)) top
  have childSmall : lt c (S (atom 4 i (negCode c))) :=
    lt_trans (Choice.negSmall c) bodySmall
  have point := MultiArchiveMax.pointSmall
    (.inl (lt_trans (Choice.negSmall c) (Choice.rightSmall 4 i (negCode c)))) small
  have headBit := (reads _ top).mpr
    ((history _ small).mp yes)
  have bodyBit := checked.2.2.2.2.1 i (negCode c)
    (RawTree.wfNegIntro formed) top headBit
  have denied := ((checked.1.1 (negCode c) bodySmall c).1 rfl).mp bodyBit
  exact fun hit => denied ((reads c childSmall).mpr ((history _ point).mp hit))

/-- Reflexivity is true at every actual update, independently of
which domain value is written and of every existing source mask. -/
theorem reflexiveResponds
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (typed : Assignment.Admissible (names h) e) :
    Responds F h historyCut current j (atom 0 x x) e := by
  intro value updated domain next
  refine ⟨S (pair (atom 0 x x) updated),?_⟩
  intro cut table large good history
  have point : lt (pair (atom 0 x x) updated) cut :=
    lt_of_lt_of_le (lt_succ_self _) large
  have admitted := Assignment.preserves typed domain next.1
  obtain ⟨z,lookup⟩ := Diagonal.existsLookup updated x
  exact (((actual _ _ good).2.tableAtoms
    x x updated z z admitted lookup lookup).1 point).mpr rfl

/-- In the actual minimum setting, the proposed pattern
forall i, not (forall j, x=x) cannot witness a raise whose degree
is smaller than the old minimum. The literal inner at the original
visible assignment is already a smaller eligible response. -/
theorem Minimum.reflexiveGuardDegree
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h nodes k old)
    (room : le nodes k)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 4 i (negCode (atom 4 j (atom 0 x x)))) e) nodes)
    (yes : mark old (atom 4 i (negCode (atom 4 j (atom 0 x x)))) e)
    (rank : Degree (atom 4 j (atom 0 x x)) degree) :
    le selected.degree degree := by
  have innerSmall : lt (pair (atom 4 j (atom 0 x x)) e) nodes :=
    MultiArchiveMax.pointSmall
      (.inl (lt_trans (Choice.negSmall (atom 4 j (atom 0 x x)))
        (Choice.rightSmall 4 i (negCode (atom 4 j (atom 0 x x)))))) small
  have originalHead : lt (pair (atom 4 i (negCode (atom 4 j (atom 0 x x)))) e) k :=
    lt_of_lt_of_le small room
  have originalInner : lt (pair (atom 4 j (atom 0 x x)) e) k :=
    lt_of_lt_of_le innerSmall room
  have currentHead := (selected.matching _ originalHead).mp yes
  have denied := prefixNegativeSelf actual selected.stable
    (RawTree.wfAllIntro j (RawTree.wfEqIntro x x)) typed
    (lt_of_lt_of_le originalHead selected.above) currentHead
  have originallyFalse : ¬ mark old (atom 4 j (atom 0 x x)) e :=
    fun hit => denied ((selected.matching _ originalInner).mp hit)
  exact le_of_not_lt
    (selected.noLowerAt selected.above selected.matching selected.stable innerSmall
      (RawTree.wfEqIntro x x) typed rank originallyFalse
      (reflexiveResponds actual typed))

#print axioms prefixNegativeSelf
#print axioms reflexiveResponds
#print axioms Minimum.reflexiveGuardDegree
end LTF.RULES.RankTail.RelativeResponses
