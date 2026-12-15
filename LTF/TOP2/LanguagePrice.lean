import LTF.A.Comprehension
import LTF.A.DefTerm

/-!
# The internal cost of deciding a list of signed requests

One application of the binary branch rule is charged to each index.
The bound d, the retained duration n and all the positions below d are
PA elements. The final observation point is chosen once for the entire
list. It may differ from the initial point. A test P can retain facts
that must still hold there.

Use the pointwise form of TOP3.Command.Reject.branch. On that frame
Prefix is a test by pointwise stability and covariance of P, yes, no.
With this test named Q i, the argument to pay is

    fun i hi _ a b => (r i hi).branch (t i hi) (P := Q i) a b

for r and t the rejections of the first and second signs. Exclusivity
is (r i hi).clash. The arithmetic interface below allows several
addresses of the same point, as in Command.Point.src.
-/
namespace LTF.TOP2.Price
open LTF.A.Model
variable {M W : Type} [Ops M] {step : M → W → W → Prop}
    {P : W → Prop} {yes no : M → W → Prop} {d i n : M}

def Prefix (P : W → Prop) (yes no : M → W → Prop) (i : M) (w : W) :=
  P w ∧ ∀ j, lt j i → yes j w ∨ no j w

def Closed (step : M → W → W → Prop) (n : M) (Q : W → Prop) :=
  ∀ {w v}, step n w v → Q w → False

/-- The two alternatives have the very same residual budget. -/
def Branches (step : M → W → W → Prop) (P : W → Prop)
    (yes no : M → W → Prop) (d : M) :=
  ∀ i, lt i d → ∀ n,
    Closed step n (fun w => Prefix P yes no i w ∧ yes i w) →
    Closed step n (fun w => Prefix P yes no i w ∧ no i w) →
    Closed step (S n) (Prefix P yes no i)

def Paid (step : M → W → W → Prop) (P : W → Prop)
    (yes no : M → W → Prop) (d i n : M) :=
  le i d ∧ ∃ w v, step n w v ∧ Prefix P yes no i w

variable [IsPA M]

private theorem paidNext (ticket : Branches step P yes no d) (hi : lt i d)
    (old : Paid step P yes no d i (S n)) : Paid step P yes no d (S i) n := by
  refine ⟨succ_le_of_lt hi,?_⟩
  apply Classical.byContradiction
  intro absent
  have blocked {w v : W} (run : step n w v) (kept : Prefix P yes no i w)
      (last : yes i w ∨ no i w) : False := by
    refine absent ⟨w,v,run,kept.1,?_⟩
    intro j hj
    rcases lt_succ.mp hj with low|rfl
    · exact kept.2 j low
    · exact last
  obtain ⟨w,v,run,kept⟩ := old.2
  exact ticket i hi n (fun e h => blocked e h.1 (.inl h.2))
    (fun e h => blocked e h.1 (.inr h.2)) run kept

/-- Induction uses a definable assertion about the existence of a
point with a given remaining duration. No recursion over an external
finite list, and no uniform code of a sequence of points, is needed. -/
theorem paidAt (ticket : Branches step P yes no d)
    (dp : Definable₂ (Paid step P yes no d))
    (start : ∃ w v, step (add d n) w v ∧ P w) :
    ∃ w v, step n w v ∧ Prefix P yes no d w := by
  let A := Paid step P yes no d
  let D := fun i => le i d → ∀ m, A (num 0) (add i m) → A i m
  have da : Definable₂ A := dp
  have desc : Definable D := by
    unfold Definable D
    apply dp_imp
    · unfold le
      definable
    apply dp_all
    apply dp_imp
    · exact app₂ da (dt_const (num 0)) (dt_add (dt_var 1) (dt_var 0))
    · exact app₂ da (dt_var 1) (dt_var 0)
  have finish : D d := by
    apply induction_on d desc
    · intro _ m g
      rwa [zero_add] at g
    · intro i ih bound m g
      have low := lt_of_lt_of_le (lt_succ_self i) bound
      apply paidNext ticket low
      apply ih (le_of_lt low) (S m)
      rw [add_succ,← succ_add]
      exact g
  obtain ⟨w,v,run,p⟩ := start
  exact (finish (le_refl _) n
    ⟨zero_le _,w,v,run,p,fun i hi => (not_lt_zero i hi).elim⟩).2

/-- A time and a single address are sufficient to test availability.
The address can be chosen from the row witnessing this very step.
The reading laws are needed only at the requested indices. -/
structure Book (step : M → W → W → Prop) (P : W → Prop)
    (yes no : M → W → Prop) (d : M) where
  code : W → M → Prop
  window : M → M → Prop
  pos : M → M → Prop
  neg : M → M → Prop
  windowDef : Definable₂ window
  posDef : Definable₂ pos
  negDef : Definable₂ neg
  realize : ∀ {n z}, window n z → ∃ w v, step n w v ∧ P w ∧ code w z
  locate : ∀ {n w v}, step n w v → P w → ∃ z, window n z ∧ code w z
  posAt : ∀ {w z}, code w z → ∀ i, lt i d → (pos i z ↔ yes i w)
  negAt : ∀ {w z}, code w z → ∀ i, lt i d → (neg i z ↔ no i w)

namespace Book

variable (b : Book step P yes no d)
include b

/-- For Command.OrbitValid, window uses the original live predicate
and z = addr i j x. Inside.graph and Inside.realize identify its
witnesses. Good.pos and Good.negative read the two signs at z. -/
theorem definablePaid : Definable₂ (Paid step P yes no d) := by
  have e : Paid step P yes no d = fun i n => le i d ∧
      ∃ z, b.window n z ∧ ∀ j, lt j i → b.pos j z ∨ b.neg j z := by
    funext i n
    apply propext
    constructor
    · rintro ⟨h,w,v,run,p,all⟩
      obtain ⟨z,seen,hz⟩ := b.locate run p
      refine ⟨h,z,seen,?_⟩
      intro j l
      have small := lt_of_lt_of_le l h
      exact (all j l).imp (b.posAt hz j small).mpr (b.negAt hz j small).mpr
    · rintro ⟨h,z,g,all⟩
      obtain ⟨w,v,run,p,hz⟩ := b.realize g
      refine ⟨h,w,v,run,p,?_⟩
      intro j l
      have small := lt_of_lt_of_le l h
      exact (all j l).imp (b.posAt hz j small).mp (b.negAt hz j small).mp
  rw [e]
  have dw := b.windowDef
  have da := b.posDef
  have dn := b.negDef
  unfold Definable₂ le
  definable

/-- All d decisions are read on the same original table at one
address z. The extra n steps are still available there. -/
theorem pay (ticket : Branches step P yes no d)
    (clash : ∀ i, lt i d → ∀ w, yes i w → no i w → False)
    (start : ∃ w v, step (add d n) w v ∧ P w) :
    ∃ w v z u, step n w v ∧ P w ∧ b.window n z ∧ b.code w z ∧
      lt u (pow (num 2) d) ∧ ∀ i, lt i d →
        (bit u i ↔ yes i w) ∧ (¬ bit u i ↔ no i w) := by
  obtain ⟨w,v,run,p,all⟩ := paidAt ticket b.definablePaid start
  obtain ⟨z,seen,hz⟩ := b.locate run p
  have desc : Definable (fun i => b.pos i z) :=
    app₂ b.posDef (dt_var 0) (dt_const z)
  obtain ⟨u,small,bits⟩ := comprehension desc d
  refine ⟨w,v,z,u,run,p,seen,hz,small,?_⟩
  intro i hi
  have readAt := (bits i hi).trans (b.posAt hz i hi)
  exact ⟨readAt,fun h => (all i hi).resolve_left (fun y => h (readAt.mpr y)),
    fun h g => clash i hi w (readAt.mp g) h⟩

end Book
#print axioms paidAt
#print axioms Book.definablePaid
#print axioms Book.pay
end LTF.TOP2.Price
