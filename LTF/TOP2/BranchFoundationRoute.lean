import LTF.TOP2.BranchFoundation

/-!
# Failure of the dynamic Foundation rate on a genuine Route

This requires the original path and the code bound. In particular
it does not assert existence of an accepted proof containing this
line in the selected context. It concerns the dynamic comparison
table only.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows Graded)
open Heredity.Expiry (Tri slots finite atOld installOld oldPresent restrictedOrigin)
open Relative (Look Scale Trace spanSize)
open Names (holds Ok Fits Pairing)
open Syntax (peak)
open Env (At)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k r x y z q n m v l H X K B d : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b} {c : Chain T h H l X}
  {A : Look (slots g p) raw} {R : Rows (slots g p) raw}
  {J : Scale c.series R A (S K)} {U : M → M → Prop}
  {w u o : StateAt c.series (Env.slots (finite g p) d) K (S (peak d))}
open Syntax (limit payment)
variable {I : Scale c.series R A (S (limit d))}

theorem Book.foundationInterval (bk : Book I U)
    (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (pos : lt (num 1) h) (path : Route c.series (finite g p) d)
    (lo : lt (num LTF.B.ZAx.foundation.form.code) d) :
    ∃ w z : state c.series (finite g p) d,
      (walk c.series (finite g p) d).Step (stages d) w z ∧
      Negative B v (num LTF.B.ZAx.foundation.form.code) w := by
  obtain ⟨w,z,step,_⟩ := path
  have paid : le (num 4) (payment (stages d) (stages d) (stages d)) :=
    le_trans (fourStages d) (le_add_right ..)
  have fit : le (add (num 4) (stages d)) (fullTime d) := by
    rw [add_comm]
    exact add_le_add_left paid _
  obtain ⟨u,part,_⟩ := Frame.cut step fit
  obtain ⟨o,first,last⟩ := (walk c.series (finite g p) d).split part
  exact ⟨o,u,last,bk.foundationNegative f hi pos lo first⟩

theorem Book.notFoundationRate (bk : Book I U)
    (f : Lines c.series (Env.edit (finite g p) d) (atomAt c.series raw U d b)
      (limit d) (ceiling d) B v d)
    (hi : le (add (ceiling d) (S (S (peak d)))) H)
    (pos : lt (num 1) h) (path : Route c.series (finite g p) d) :
    ¬ RateCost c.series (finite g p) (limit d) (S (peak d)) d B v (stages d)
        (num LTF.B.ZAx.foundation.form.code) := by
  intro rate
  obtain ⟨w,z,step,no⟩ := bk.foundationInterval f hi pos path rate.1
  exact rate.2 w z step no

#print axioms Book.foundationInterval
#print axioms Book.notFoundationRate
end LTF.TOP3.Command.Age.Matrix
