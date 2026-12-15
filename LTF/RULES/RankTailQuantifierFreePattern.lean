import LTF.RULES.RankTailEqualityCounter
import LTF.RULES.RankTailQuantifierFree

/-! Transport a whole internally finite quantifier-free body along
an actual replacement that preserves its atomic pattern. The name
construction is separate: all uses here retain the same Boolean
reading and the two given actual assignment updates. -/
namespace LTF.RULES.RankTail.WindowPatch
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h p plan top r chosen e i j key : M}

/-- Membership atoms, like equality atoms, are unchanged by this
patch. The proof uses the actual key's constructor, not a rank bound. -/
theorem membershipPreserved (predicate : Definable P)
    (selected : Truncate.Universal chosen) :
    Truncate.Read (Terminal P h p plan top r chosen) (atom 1 i j) e ↔
      Truncate.Read P (atom 1 i j) e := by
  obtain ⟨key,graph⟩ := Key.total e (atom 1 i j) (num 0)
  have leaf := Key.leaf graph ⟨i,j,.inr (.inl rfl)⟩
  have ordinary : ¬ Truncate.Universal key := by
    obtain ⟨a,b,rfl,_,_⟩ := graph.mem
    rintro ⟨x,y,equal⟩
    have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    omega
  have different : key ≠ chosen := fun same => ordinary (same.symm ▸ selected)
  have terminal : Terminal P h p plan top r chosen key ↔ P key := by
    constructor
    · rintro (⟨yes,_⟩ | same)
      · exact yes
      · exact (different same).elim
    · exact fun yes => .inl ⟨yes,.inl ordinary⟩
  have before : Truncate.Read P (atom 1 i j) e ↔ P key :=
    (Truncate.readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  have after : Truncate.Read (Terminal P h p plan top r chosen) (atom 1 i j) e ↔
      Terminal P h p plan top r chosen key :=
    (Truncate.readAt graph).trans
      (BooleanValue.truthLeaf (terminalDefined predicate h p plan top r chosen) leaf)
  exact after.trans (terminal.trans before.symm)

end LTF.RULES.RankTail.WindowPatch

namespace LTF.RULES.RankTail.QuantifierFree
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {c e f g i x y : M}

def MembershipAt (P : M → Prop) (e : M) :=
  ∀ a b x y, Lookup e a x → Lookup e b y →
    (Truncate.Read P (atom 1 a b) e ↔ Names.mem x y)

theorem codedMembership (z e : M) : MembershipAt (Coded.Terminal z) e :=
  fun _ _ _ _ left right => Coded.membership z left right

theorem windowMembership {h p plan top r chosen z : M}
    (selected : Truncate.Universal chosen) :
    MembershipAt (WindowPatch.Terminal (Coded.Terminal z) h p plan top r chosen) e := by
  intro a b x y left right
  exact (WindowPatch.membershipPreserved (Coded.terminalDefined z) selected).trans
    (Coded.membership z left right)

/-- The induction covers the actual internal Boolean code, with no
external bound on its depth. Equality and membership may both occur. -/
theorem readAgreement (predicate : Definable P)
    (equal : ∀ a b,
      Truncate.Read P (atom 0 a b) f ↔ Truncate.Read P (atom 0 a b) g)
    (memberAt : ∀ a b,
      Truncate.Read P (atom 1 a b) f ↔ Truncate.Read P (atom 1 a b) g)
    (member : Form c) : Truncate.Read P c f ↔ Truncate.Read P c g := by
  let R := fun d : M => Form d →
    (Truncate.Read P d f ↔ Truncate.Read P d g)
  have dp : Definable R := by
    unfold Definable R
    exact dp_imp (app₁ defined (dt_var 0))
      (dp_iff
        (app₂ (Truncate.defined predicate) (dt_var 0) (dt_const f))
        (app₂ (Truncate.defined predicate) (dt_var 0) (dt_const g)))
  suffices R c from this member
  apply strong_induction_on c dp
  intro d ih member
  obtain ⟨a,b,shape⟩ := RawTree.wfCases (formed member)
  rcases shape with rfl | rfl | ⟨rfl,wa⟩ | ⟨rfl,wa,wb⟩ | ⟨rfl,wb⟩
  · exact equal a b
  · exact memberAt a b
  · exact (Truncate.negation predicate a f).trans
      ((not_congr (ih a (Choice.negSmall a) (RankBoolean.negative member))).trans
        (Truncate.negation predicate a g).symm)
  · have children := RankBoolean.implication member
    exact (Truncate.implication predicate a b f).trans
      ((imp_congr
        (ih a (Choice.leftSmall 3 a b) children.1)
        (ih b (Choice.rightSmall 3 a b) children.2)).trans
        (Truncate.implication predicate a b g).symm)
  · obtain ⟨_,degree,rank,small⟩ :=
      RankBoolean.leafFamily member ⟨a,b,.inr (.inr rfl)⟩
    exact (lt_irrefl (num 16)
      (lt_of_le_of_lt (universalDegreeLower rank) small)).elim

/-- A single update needs precisely the self, outgoing and incoming
membership comparisons. All other coordinates retain their values. -/
theorem membershipUpdates
    (left : Assignment.Change e i x f) (right : Assignment.Change e i y g)
    (self : Names.mem x x ↔ Names.mem y y)
    (outgoing : ∀ name value, Lookup e name value →
      (Names.mem x value ↔ Names.mem y value))
    (incoming : ∀ name value, Lookup e name value →
      (Names.mem value x ↔ Names.mem value y))
    (firstAtomic : MembershipAt P f) (secondAtomic : MembershipAt P g) :
    ∀ a b, Truncate.Read P (atom 1 a b) f ↔ Truncate.Read P (atom 1 a b) g := by
  intro a b
  by_cases atFirst : a = i
  · subst a
    by_cases atSecond : b = i
    · subst b
      exact (firstAtomic i i x x left.1 left.1).trans
        (self.trans (secondAtomic i i y y right.1 right.1).symm)
    · obtain ⟨value,read⟩ := Diagonal.existsLookup e b
      exact (firstAtomic i b x value left.1 (left.2 b atSecond value read)).trans
        ((outgoing b value read).trans
          (secondAtomic i b y value right.1 (right.2 b atSecond value read)).symm)
  · by_cases atSecond : b = i
    · subst b
      obtain ⟨value,read⟩ := Diagonal.existsLookup e a
      exact (firstAtomic a i value x (left.2 a atFirst value read) left.1).trans
        ((incoming a value read).trans
          (secondAtomic a i value y (right.2 a atFirst value read) right.1).symm)
    · obtain ⟨one,first⟩ := Diagonal.existsLookup e a
      obtain ⟨two,second⟩ := Diagonal.existsLookup e b
      exact (firstAtomic a b one two
        (left.2 a atFirst one first) (left.2 b atSecond two second)).trans
        (secondAtomic a b one two
          (right.2 a atFirst one first) (right.2 b atSecond two second)).symm

/-- The complete body is preserved in the same reading. The
replacement name supplies the three membership comparisons; no
logical or source-completion condition is part of this transport. -/
theorem updateRead (predicate : Definable P) (member : Form c)
    (left : Assignment.Change e i x f) (right : Assignment.Change e i y g)
    (firstAbsent : ∀ name, ¬ Lookup e name x)
    (secondAbsent : ∀ name, ¬ Lookup e name y)
    (self : Names.mem x x ↔ Names.mem y y)
    (outgoing : ∀ name value, Lookup e name value →
      (Names.mem x value ↔ Names.mem y value))
    (incoming : ∀ name value, Lookup e name value →
      (Names.mem value x ↔ Names.mem value y))
    (firstEquality : Truncate.AtomicAt P f) (secondEquality : Truncate.AtomicAt P g)
    (firstMembership : MembershipAt P f) (secondMembership : MembershipAt P g) :
    Truncate.Read P c f ↔ Truncate.Read P c g :=
  readAgreement predicate
    (EqualityCounter.updateAtoms left right firstAbsent secondAbsent
      firstEquality secondEquality)
    (membershipUpdates left right self outgoing incoming firstMembership secondMembership)
    member

#print axioms codedMembership
#print axioms windowMembership
#print axioms readAgreement
#print axioms membershipUpdates
#print axioms updateRead
end LTF.RULES.RankTail.QuantifierFree
