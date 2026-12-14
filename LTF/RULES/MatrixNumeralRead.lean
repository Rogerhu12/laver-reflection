import LTF.RULES.MatrixOldNames
import LTF.TOP3.RelativeNumerals

/-! Literal arithmetic at the actual atomic labels.  Positive equality
and membership of two original numeral names read exactly as equality
and order in the PA model.  A negative sign rejects the same relation;
no completeness assumption on the two signs is used. -/
namespace LTF.RULES.MatrixNumeralRead
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta)
open MatrixOldNames (AtOld)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x n m : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p)
    (Heredity.Expiry.look g p) (S K)}
  {w : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

theorem leafSmall {c : M} (one : le (S (num 0)) j) (leaf : ¬ Height.Nonleaf c) :
    Small j c := by
  have rank := Rank.leafAt leaf
  exact ⟨by rw [rank.1]; exact zero_le _,by rw [rank.2,numeral 0]; exact one⟩

variable (book : Book J U)
  (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
    (atomAt L raw U d b) K (spanSize (S K)) B v d)
  (positive : lt (num 0) h)
include book lines positive

theorem equalRead (low : lt (equal i x) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m)) :
    Positive B v (equal i x) w ↔ n = m := by
  obtain ⟨k,link⟩ := Stack.link (zero_le _) w.2.property
  have bound := Scale.incLe (indexBound (w := w) link)
  have seen := sight (w := w) (J.low bound)
  have read := book.eqHere (w := w) lines low link left.1 right.1
  constructor
  · intro yes
    have literal := (Relative.Rigid.numbers J
      (Heredity.Expiry.restrictedOrigin g p) positive bound).literal
      seen left.2 right.2 ⟨n,rfl⟩ ⟨m,rfl⟩ (read.mp yes)
    exact (H6.Names.ord_inj literal).2
  intro same
  apply read.mpr
  rw [same]
  exact J.refl bound seen (Heredity.Expiry.oldPresent g p right.2)

theorem memberRead (low : lt (LTF.H.pack 1 [i,x]) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m)) :
    Positive B v (LTF.H.pack 1 [i,x]) w ↔ lt n m := by
  obtain ⟨k,link⟩ := Stack.link (zero_le _) w.2.property
  have bound : le k (S K) := le_trans (indexBound (w := w) link)
    (le_of_lt (lt_succ_self _))
  have seen := sight (w := w) (J.low bound)
  have read := book.memHere (w := w) lines low link left.1 right.1
  constructor
  · intro yes
    obtain ⟨a,less,near⟩ :=
      (J.atBeta (Heredity.Expiry.restrictedOrigin g p) right.2).mp (read.mp yes)
    have literal := (Relative.Rigid.numbers J
      (Heredity.Expiry.restrictedOrigin g p) positive bound).literal
      seen left.2 (Relative.Look.betaBelow right.2 less) ⟨n,rfl⟩ ⟨a,rfl⟩ near
    rw [(H6.Names.ord_inj literal).2]
    exact less
  intro less
  exact read.mpr ((J.atBeta (Heredity.Expiry.restrictedOrigin g p) right.2).mpr
    ⟨n,less,J.refl bound seen (Heredity.Expiry.oldPresent g p left.2)⟩)

theorem negativeEqual (room : le (add (spanSize (S K)) j) H)
    (one : le (S (num 0)) j) (low : lt (equal i x) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m))
    (no : Negative B v (equal i x) w) : n ≠ m := by
  intro same
  exact lines.clash w (book.leaves (Heredity.Expiry.finite g p) d) room low
    (leafSmall one (notNode (by decide : 0 < 2) i x))
    ((equalRead book lines positive low left right).mpr same) no

theorem negativeMember (room : le (add (spanSize (S K)) j) H)
    (one : le (S (num 0)) j) (low : lt (LTF.H.pack 1 [i,x]) d)
    (left : AtOld w i (beta n)) (right : AtOld w x (beta m))
    (no : Negative B v (LTF.H.pack 1 [i,x]) w) : ¬ lt n m := by
  intro less
  exact lines.clash w (book.leaves (Heredity.Expiry.finite g p) d) room low
    (leafSmall one (notNode (by decide : 1 < 2) i x))
    ((memberRead book lines positive low left right).mpr less) no

#print axioms equalRead
#print axioms memberRead
#print axioms negativeEqual
#print axioms negativeMember
end LTF.RULES.MatrixNumeralRead
