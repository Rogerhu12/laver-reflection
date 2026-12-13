import LTF.A.Entry
import LTF.A.DefTerm

/-!
# Existence of a coherent table at an arbitrary cutoff

Induct on the portion of the domain on which the equations hold. Updating
both entire tables by one transition preserves the old portion and computes
one more row. Induction uses only the defining formula of HasTable.
-/
namespace LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

private theorem dp_true : DP (M:=M) (n:=n) (fun _ => True) := by
  have d := dp_eq (n:=n) (dt_const (num 0 : M)) (dt_const (num 0 : M))
  simpa using d

private theorem dp_false : DP (M:=M) (n:=n) (fun _ => False) := by
  simpa using dp_not (dp_true (M:=M) (n:=n))

private theorem dt_node {f g : (Fin n → M) → M} (i : Nat) (a : DT f) (b : DT g) :
    DT (fun e => node i (f e) (g e)) := dt_pair (dt_const _) (dt_pair a b)

local macro "table_def" : tactic =>
  `(tactic| repeat' first
       | apply dt_var
       | apply dt_const
       | apply dt_pair
       | apply dt_node
       | apply dt_add
       | apply dt_pow
       | apply dp_true
       | apply dp_false
       | apply dp_tb
       | apply dp_mark
       | apply dp_eq
       | apply dp_lt
       | apply dp_and
       | apply dp_or
       | apply dp_iff
       | apply dp_imp
       | apply dp_all
       | apply dp_ex)

set_option maxHeartbeats 1200000 in
theorem available_def (B : M) : Definable₄ (Entry (fun _ => True) B) := by
  unfold Definable₄ Entry Ready S
  table_def

set_option maxHeartbeats 1200000 in
theorem positive_def (B : M) : Definable₄ (Entry id B) := by
  unfold Definable₄ Entry Ready S id
  table_def

theorem table_definable (B : M) : Definable (HasTable B) := by
  unfold Definable HasTable Accurate
  table_def


variable [IsPA M] {B n s u : M}

theorem extend_table (h : HasTable B n) : HasTable B (S n) := by
  obtain ⟨s,u,_,_,acc⟩ := h
  have av : Definable₂ (Entry (fun _ => True) B s u) :=
    app₄ (available_def B) (dt_const s) (dt_const u) (dt_var 0) (dt_var 1)
  have pos : Definable₂ (Entry id B s u) :=
    app₄ (positive_def B) (dt_const s) (dt_const u) (dt_var 0) (dt_var 1)
  obtain ⟨t,ht,tm⟩ := square av B
  obtain ⟨r,hr,rm⟩ := square pos B
  refine ⟨t,r,ht,hr,?_⟩
  intro c a hn hc ha
  have ag : Agree B c s u t r := by
    intro d b hd hb
    have hdb := lt_trans hd hc
    have f := acc d b (lt_of_lt_of_le hd (lt_succ.mp hn)) hdb hb
    exact ⟨f.1.trans (tm d b hdb hb).symm, f.2.trans (rm d b hdb hb).symm⟩
  exact ⟨(tm c a hc ha).trans (entry_congr ag ha), (rm c a hc ha).trans (entry_congr ag ha)⟩

theorem has_table (B : M) : HasTable B B := by
  refine induction_on B (table_definable B) ?_ (fun _ => extend_table)
  exact ⟨num 0,num 0,two_pow_pos _,two_pow_pos _,fun c _ h => (not_lt_zero c h).elim⟩

end LTF.A.Model
