import LTF.A.DefTerm
import LTF.H.Append
import LTF.H.EvalRows

/-! A row can be appended without changing the answers to any earlier
query. This includes negative tests for a previous positive result. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] {B c n r i : M}

def Occurs (B c n r : M) := ∃ j, lt j n ∧ Digit B c j r

theorem occurs_def (B : M) {k : Nat} {f g h : (Fin k → M) → M}
    (df : DT f) (dg : DT g) (dh : DT h) :
    DP (fun e => Occurs B (f e) (g e) (h e)) := by
  have d : Definable₄ (Occurs (M := M)) := by
    unfold Definable₄ Occurs Digit S
    definable
  exact app₄ d (dt_const B) df dg dh

def Saturated (B c n : M) :=
  ∀ r, lt r B → EvalStep (Seen B c n) r → Occurs B c n r

variable [IsPA M]

theorem Run.before (run : Run B c n) (hb : lt (num 1) B)
    (hi : le i n) (r : M) : Seen B (pushDigit B c n r) i = Seen B c i := by
  funext k xs
  apply propext
  constructor
  · rintro ⟨j,hj,d⟩
    obtain ⟨v,old,_⟩ := run.2 j (lt_of_lt_of_le hj hi)
    have e := digit_unique d (push_keep (lt_of_lt_of_le hj hi) old hb)
    exact ⟨j,hj,e.symm ▸ old⟩
  · rintro ⟨j,hj,d⟩
    exact ⟨j,hj,push_keep (lt_of_lt_of_le hj hi) d hb⟩

theorem Run.append (run : Run B c n) (hb : lt (num 1) B)
    (hr : lt r B) (step : EvalStep (Seen B c n) r) :
    Run B (pushDigit B c n r) (S n) := by
  refine ⟨push_lt run.1 hr, ?_⟩
  intro i hi
  rcases lt_succ.mp hi with lo | rfl
  · obtain ⟨x,d,s⟩ := run.2 i lo
    exact ⟨x,push_keep lo d hb,by rw [run.before hb (le_of_lt lo)]; exact s⟩
  · refine ⟨r,push_last run.1 hr,?_⟩
    rw [run.before hb (.inr rfl)]
    exact step

end LTF.H
