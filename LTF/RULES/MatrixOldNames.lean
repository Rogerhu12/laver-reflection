import LTF.RULES.MatrixOldZero

/-! Old names on the actual matrix assignment.  A fixed original name
is preserved by the full common-extension relation, including its final
coordinate increase.  Installation retains the actual column, time and
whole stack age. -/
namespace LTF.RULES.MatrixOldNames
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Heredity (Graded)
open Names (beta)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R j i x y n m : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : M → M → M → Prop} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {w z : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j}

def AtOld (w : StateAt L (Env.slots (Heredity.Expiry.finite g p) d) K j)
    (i x : M) :=
  Env.At d b w.1.arg i x ∧ Names.Ok s (w.1.col (num 0)) x

theorem oldLater (step : Point.Step n w.1 z.1)
    (old : Names.Ok s (w.1.col (num 0)) x) :
    Names.Ok s (z.1.col (num 0)) x := by
  have low : le (w.1.col (num 0)) (z.1.col (num 0)) := by
    rcases zero_le n with positive|zero
    · exact le_of_lt ((Point.forward step positive).before (zero_le _) (zero_le _))
    rw [← zero] at step
    rw [Point.same step]
    exact le_refl _
  exact ⟨z.1.front.bound (zero_le _),old.2.mono low low⟩

theorem later (old : AtOld w i x)
    (step : (Space L (Env.slots (Heredity.Expiry.finite g p) d) K j).Step n w z) :
    AtOld z i x :=
  ⟨by rw [step.1.2.1]; exact old.1,oldLater step.1 old.2⟩

theorem edited (old : AtOld w i x)
    (change : Update (Env.edit (Heredity.Expiry.finite g p) d) y w z)
    (different : i ≠ y) : AtOld z i x := by
  refine ⟨(change.1.2.2 _ different _).mp old.1,?_⟩
  rw [← change.1.2.1]
  exact old.2

private def fixed (room : lt (num 0) R) (i x : M)
    (fix : ∀ k, lt h s → Row T h k → Names.push s t k x = x) :
    Prefix (Env.slots (Heredity.Expiry.finite g p) d) R where
  holds a C := Env.At d b a i x ∧ Names.Ok s (C (num 0)) x
  move := by
    rintro C a k front valid row top old
    change Env.Good (Heredity.Expiry.slots g p) d b (C (num 0)) a at valid
    have low := (front.map top).bound (zero_le _)
    have base : lt h s := lt_of_le_of_lt front.start old.2.1
    have same : (Heredity.Expiry.slots g p).push k x = x :=
      ((Heredity.Expiry.restrictedOrigin g p).step old.2 row low).trans (fix k base row)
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

theorem carried
    (fix : ∀ k, lt h s → Row T h k → Names.push s t k x = x)
    (room : lt (num 0) (add R j)) (path : Further R w z) (old : AtOld w i x) :
    AtOld z i x :=
  path.2 (fixed room i x fix) old

theorem numberCarried (positive : lt (num 0) h)
    (room : lt (num 0) (add R j)) (path : Further R w z)
    (old : AtOld w i (beta n)) : AtOld z i (beta n) :=
  carried (fun k base row => Names.betaPush positive base row n) room path old

theorem install (w : StateAt L
    (Env.slots (Heredity.Expiry.finite g p) d) K j)
    (low : lt i d) (old : Names.Ok s (w.1.col (num 0)) x) :
    ∃ z, Update (Env.edit (Heredity.Expiry.finite g p) d) i w z ∧ AtOld z i x := by
  obtain ⟨a,valid,off,hit⟩ := Env.install (Heredity.Expiry.finite g p)
    w.1.valid low (Heredity.Expiry.oldPresent g p old)
  let z : Point L (Env.slots (Heredity.Expiry.finite g p) d) :=
    ⟨w.1.col,w.1.time,a,w.1.bound,w.1.src,w.1.front,valid⟩
  exact ⟨(z,w.2),⟨⟨rfl,rfl,off⟩,rfl⟩,hit,old⟩

#print axioms carried
#print axioms numberCarried
#print axioms install
end LTF.RULES.MatrixOldNames
