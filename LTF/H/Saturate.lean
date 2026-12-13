import LTF.H.Extend
import LTF.H.Decode

/-! # Internal saturation of an evaluation tape

Compare valid tapes by inclusion of sets of row codes. At stage i either
some extension contains i, or no extension can add i. In both cases all
earlier decisions persist. This only uses induction on a definable
predicate in the PA model. No length bound on derivations is needed. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M] [IsPA M] {B c n : M}

private def Contains (B c n f m : M) :=
  ∀ r, Occurs B c n r → Occurs B f m r

private def Maximal (B k c n : M) :=
  ∀ f m, Run B f m → Contains B c n f m →
    ∀ r, lt r k → Occurs B f m r → Occurs B c n r

private def Stage (B k : M) :=
  ∃ c n, Run B c n ∧ Maximal B k c n

omit [IsPA M] in
private theorem stage_def (B : M) : Definable (Stage B) := by
  unfold Definable Stage Maximal Contains
  repeat' first
    | apply app₂ (run_def B) | apply occurs_def B
    | apply dp_ex | apply dp_and | apply dp_all | apply dp_imp | apply dp_lt
    | apply dt_var | apply dt_const

private theorem stage (B k : M) : Stage B k := by
  apply induction_on k (stage_def B)
  · have h : Run B (num 0) (num 0) := by
      refine ⟨by rw [pow_zero]; exact zero_lt_one, ?_⟩
      exact fun i hi => False.elim (not_lt_zero i hi)
    exact ⟨_,_,h,fun _ _ _ _ r hr => False.elim (not_lt_zero r hr)⟩
  · rintro i ⟨c,n,run,max⟩
    by_cases possible : ∃ f m, Run B f m ∧ Contains B c n f m ∧ Occurs B f m i
    · obtain ⟨f,m,t,sub,yes⟩ := possible
      refine ⟨f,m,t,?_⟩
      intro g j hg inc r hr hit
      rcases lt_succ.mp hr with lo | rfl
      · exact sub r (max g j hg (fun x hx => inc x (sub x hx)) r lo hit)
      · exact yes
    · refine ⟨c,n,run,?_⟩
      intro g j hg inc r hr hit
      rcases lt_succ.mp hr with lo | rfl
      · exact max g j hg inc r lo hit
      · exact False.elim (possible ⟨g,j,hg,inc,hit⟩)

theorem saturate (hb : lt (num 1) B) : ∃ c n, Run B c n ∧ Saturated B c n := by
  obtain ⟨c,n,run,max⟩ := stage B B
  refine ⟨c,n,run,?_⟩
  intro r hr st
  refine max _ _ (run.append hb hr st) ?_ r hr ⟨n,lt_succ_self _,push_last run.1 hr⟩
  rintro v ⟨i,hi,d⟩
  exact ⟨i,lt_trans hi (lt_succ_self _),push_keep hi d hb⟩

end LTF.H
