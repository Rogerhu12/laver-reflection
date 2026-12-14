import LTF.TOP3.RunSpan

/-! Variables above the actual internal span are absent, in the
sense of the arithmetic occurrence program itself. -/
namespace LTF.TOP3.Run
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
open LTF.B LTF.LA2.Checker
variable {M : Type} [Ops M] [IsPA M] {x i j a : M}

private theorem bothSmall (e : le (S (upper i j)) x) : i ≠ x ∧ j ≠ x := by
  have h := lt_of_lt_of_le (lt_succ_self _) e
  constructor
  · intro z
    have l := lt_of_le_of_lt (lowerLeft i j) h
    rw [z] at l
    exact lt_irrefl _ l
  intro z
  have l := lt_of_le_of_lt (lowerRight i j) h
  rw [z] at l
  exact lt_irrefl _ l

private theorem freshDef (x : M) : Definable
    (fun a => WF a → le (width a) x → flag x a = num 0) := by
  have e (a : M) : le (width a) x ↔ ∃ k, eval Raw.span a = k ∧ le k x :=
    ⟨fun z => ⟨_,rfl,z⟩,fun ⟨_,rfl,z⟩ => z⟩
  unfold Definable
  simp only [e]
  unfold flag le
  repeat' first
    | apply dpWf
    | apply app₂ (R := fun a z : M => eval Raw.span a = z) (evalDef Raw.span)
    | apply app₂ (R := fun a z : M => eval Raw.free a = z) (evalDef Raw.free)
    | apply dp_imp
    | apply dp_ex
    | apply dp_or
    | apply dp_and
    | apply dp_lt
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem avoids (a x : M) : WF a → le (width a) x → flag x a = num 0 := by
  apply strong_induction_on a (freshDef x)
  intro z prior w h
  cases shape w with
  | eq i j =>
    rw [widthEq] at h
    exact unusedEq (bothSmall h).1 (bothSmall h).2
  | mem i j =>
    rw [widthMem] at h
    exact unusedMem (bothSmall h).1 (bothSmall h).2
  | neg u wu =>
    rw [widthNeg] at h
    exact unusedNeg (prior u (Command.Height.negSmall u) wu h)
  | imp u v wu wv =>
    rw [widthImp] at h
    exact unusedImp
      (prior u (Command.Height.left ..) wu (le_trans (lowerLeft ..) h))
      (prior v (Command.Height.right ..) wv (le_trans (lowerRight ..) h))
  | all i u wu =>
    rw [widthAll] at h
    exact unusedAll (prior u (Command.Height.sub ..) wu (le_trans (lowerRight ..) h))

theorem above (w : WF a) (h : le (width a) x) : Absent x a :=
  (result ..).mpr (avoids a x w h)

#print axioms above
end LTF.TOP3.Run
