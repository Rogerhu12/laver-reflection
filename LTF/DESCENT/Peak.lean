import LTF.DESCENT.Tape
import LTF.TOP3.High

/-! Only a largest *occurring* checked E index is required. Its
literal comes from the unchanged host, even when the occurrence
is exposed by clipping a mixed proof. No E data are needed if the
tape uses only ZF. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6 LTF.B.HeadCheck
open LTF.I.References (Checked)
variable {M : Type} [Ops M] [IsPA M] {d m n c : M}

def extra (m c p : M) := row c (one 0 (one 8 m)) p

def Uses (d m : M) := ∃ c i p, Drops d i (extra m c p) ∧ Checked (extra m c (num 0)) c

omit [IsPA M] in
theorem useDef (d : M) : Definable (Uses d) := by
  unfold Definable Uses extra row one
  apply dp_ex
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ (drops_def d)
    all_goals repeat' first | apply dt_pair | apply dt_const | apply dt_var
  apply app₂ World.checkedDef
  all_goals repeat' first | apply dt_pair | apply dt_const | apply dt_var

theorem extraProgram (h : Checked (extra m c (num 0)) c) :
    Runs (B.Raw.instanceCode B.embedding) m c := by
  let ρ : Fin 8 → M := ext m (ext (extra m c (num 0)) (fun _ => num 0))
  apply TOP3.High.codeAt ρ _ h
  simp only [I.Instruction.schemeAt,I.Instruction.starts,sat_ex,sat]
  exact ⟨c,num 0,rfl⟩

theorem usesBound (h : Uses d m) : lt m d := by
  obtain ⟨c,i,p,line,_⟩ := h
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_add_right _ _) (Time.rowHeight m c p))
    (lt_succ.mp line.2.1)

def Peak (d m : M) := Uses d m ∧ ∀ n, Uses d n → le n m

theorem maximum {R : M → Prop} (d : M) (dr : Definable R) (bound : ∀ {m}, R m → lt m d) :
    (∀ m, ¬ R m) ∨ ∃ m, R m ∧ ∀ n, R n → le n m := by
  let P := fun t => (∀ m, lt m t → ¬ R m) ∨
    ∃ m, R m ∧ lt m t ∧ ∀ n, lt n t → R n → le n m
  have dp : Definable P := by
    unfold P le
    definable
  have start : P (num 0) := .inl fun m h => (not_lt_zero m h).elim
  have step : ∀ t, P t → P (S t) := by
    intro t ih
    by_cases cur : R t
    · exact .inr ⟨t,cur,lt_succ_self t,fun _ smaller _ => lt_succ.mp smaller⟩
    have earlier : ∀ n, lt n (S t) → R n → lt n t := by
      intro n h u
      rcases lt_succ.mp h with old | rfl
      · exact old
      exact (cur u).elim
    rcases ih with blank | ⟨m,hit,hm,largest⟩
    · exact .inl fun n h u => blank n (earlier n h u) u
    exact .inr ⟨m,hit,lt_trans hm (lt_succ_self _),fun n h u => largest n (earlier n h u) u⟩
  rcases induction_on d dp start step with blank | ⟨m,hit,_,largest⟩
  · exact .inl fun n u => blank n (bound u) u
  exact .inr ⟨m,hit,fun n u => largest n (bound u) u⟩

theorem lastIndex (d : M) : (∀ m, ¬ Uses d m) ∨ ∃ m, Peak d m :=
  maximum d (useDef d) usesBound

end LTF.DESCENT
