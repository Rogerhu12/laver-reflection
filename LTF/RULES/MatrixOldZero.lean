import LTF.RULES.MatrixShortNonlogical
import LTF.TOP3.FullFixed

/-! The original zero name on the actual matrix assignment.  A
common extension preserves its fixed-coordinate predicate, and no
positive membership sign can put an element into this very zero.
The result uses the original graded rows and the same comparison book. -/
namespace LTF.RULES.MatrixOldZero
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Names (beta)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x rankBound : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

def AtZero (w : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j) (i : M) :=
  Env.At d b w.1.arg i (beta (num 0)) ∧
    Names.Ok s (w.1.col (num 0)) (beta (num 0))

private def fixed (positive : lt (num 0) h) (room : lt (num 0) R) (i : M) :
    Prefix (Env.slots (Heredity.Expiry.finite g p) d) R where
  holds a C :=
    Env.At d b a i (beta (num 0)) ∧ Names.Ok s (C (num 0)) (beta (num 0))
  move := by
    rintro C a k front valid row top old
    change Env.Good (Heredity.Expiry.slots g p) d b (C (num 0)) a at valid
    have low := (front.map top).bound (zero_le _)
    have base : lt h s := lt_of_le_of_lt front.start old.2.1
    have same : (Heredity.Expiry.slots g p).push k (beta (num 0)) = beta (num 0) :=
      ((Heredity.Expiry.restrictedOrigin g p).step old.2 row low).trans
        (Names.betaPush positive base row _)
    refine ⟨?_,low,?_⟩
    · have moved := Env.moved (Heredity.Expiry.finite g p) valid row low old.1
      rwa [same] at moved
    have up := T.act_ge (le_of_lt old.2.1) k
    exact old.2.2.mono up up
  raise := by
    rintro C D a front final valid eq high old
    refine ⟨old.1,?_⟩
    rw [← eq _ room]
    exact old.2

theorem carried (positive : lt (num 0) h) (room : lt (num 0) (add R j))
    (path : Further R w z) (old : AtZero w i) : AtZero z i :=
  path.2 (fixed positive room i) old

theorem edited (old : AtZero w i)
    (change : Update (Env.edit (Heredity.Expiry.finite g p) d) x w z)
    (different : i ≠ x) : AtZero z i := by
  refine ⟨(change.1.2.2 _ different _).mp old.1,?_⟩
  rw [← change.1.2.1]
  exact old.2

theorem install (positive : lt (num 0) h) (w : StateAt L
    (Env.slots (Heredity.Expiry.finite g p) d) K j) (low : lt i d) :
    ∃ z, Update (Env.edit (Heredity.Expiry.finite g p) d) i w z ∧ AtZero z i := by
  have old : Names.Ok s (w.1.col (num 0)) (beta (num 0)) :=
    ⟨w.1.front.bound (zero_le _),Names.betaDepth (lt_of_lt_of_le positive w.1.front.start)⟩
  obtain ⟨a,valid,off,hit⟩ := Env.install (Heredity.Expiry.finite g p)
    w.1.valid low (Heredity.Expiry.oldPresent g p old)
  let z : Point L (Env.slots (Heredity.Expiry.finite g p) d) :=
    ⟨w.1.col,w.1.time,a,w.1.bound,w.1.src,w.1.front,valid⟩
  exact ⟨(z,w.2),⟨⟨rfl,rfl,off⟩,rfl⟩,hit,old⟩

variable {U : M → M → Prop}
  {J : Scale L (Heredity.Expiry.restrictedRows g p) (Heredity.Expiry.look g p) (S K)}

theorem noMember (book : Book J U)
    (lines : Lines L (Env.edit (Heredity.Expiry.finite g p) d)
      (atomAt L raw U d b) K (spanSize (S K)) B v d)
    (low : lt (LTF.H.pack 1 [x,i]) d) (old : AtZero w i)
    (yes : Positive B v (LTF.H.pack 1 [x,i]) w) : False := by
  have small : lt x d :=
    lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..)) low
  have valid : Env.Good (Heredity.Expiry.slots g p) d b
      (w.1.col (num 0)) w.1.arg := w.1.valid
  obtain ⟨a,atName⟩ := valid.get small
  obtain ⟨k,link⟩ := Stack.link (zero_le _) w.2.property
  have member := (book.memHere (w := w) lines low link atName old.1).mp yes
  obtain ⟨y,entry,_⟩ := member
  exact H6.History.empty y ((g.base.entry old.2 y).mp entry).2

#print axioms carried
#print axioms install
#print axioms noMember
end LTF.RULES.MatrixOldZero
