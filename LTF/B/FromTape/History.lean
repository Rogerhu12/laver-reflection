import LTF.B.FromTape.Defs
import LTF.A.DropModel

/-! A graph for one internal recursion, and a reverse-indexed stack.
All induction predicates have explicit definability proofs. -/
namespace LTF.B.FromTape
open LTF.A.Model LTF.B.HeadCheck
variable {M : Type} [Ops M]

def Reach (f : Raw.A) (x d k z : M) : Prop :=
  ∀ s : M, (mark s (num 0) d ∧
    ∀ i, (∃ t, k = add i t) → ∀ u v, mark s i u →
      Runs f (pair x (pair i u)) v → mark s (S i) v) → mark s k z

def Stack (P : M → M → Prop) (i z : M) : Prop :=
  ∀ j, lt j (S i) → ∃ b v t, add b j = i ∧ Drops z b (pair v t) ∧ P j v

theorem reach_def (f : Raw.A) (x d : M) : Definable₂ (Reach f x d) := by
  have dr := dRuns (M := M) f
  unfold Definable₂ Reach mark bit pair S
  definable

theorem stack_def {P : M → M → Prop} (dp : Definable₂ P) :
    Definable₂ (Stack P) := by
  unfold Definable₂ Stack Drops DropClosed mark bit pair S
  definable

variable [IsPA M] {f : Raw.A} {x d i z v : M} {P : M → M → Prop}

theorem Reach.step (h : Reach f x d i z)
    (g : Runs f (pair x (pair i z)) v) : Reach f x d (S i) v := by
  intro s hs
  refine hs.2 i ⟨num 1,rfl⟩ z v ?_ g
  apply h s
  refine ⟨hs.1,fun j hj => hs.2 j ?_⟩
  obtain ⟨t,ht⟩ := hj
  exact ⟨S t, by rw [add_succ,ht]⟩

theorem Stack.step (h : Stack P i z) (a : P (S i) v) :
    Stack P (S i) (pair v z) := by
  intro j hj
  rcases lt_succ.mp hj with hj | rfl
  · obtain ⟨b,w,t,e,get,ok⟩ := h j hj
    exact ⟨S b,w,t,by rw [succ_add,e],drops_next v get,ok⟩
  · exact ⟨num 0,v,z,zero_add _,drops_start _,a⟩

theorem stack_run (dp : Definable₂ P) (x i : M) (zero : P (num 0) (num 0))
    (step : ∀ j u, Stack P j u → ∃ w,
      Runs f (pair x (pair j u)) (pair w u) ∧ P (S j) w) :
    ∃ z, Reach f x (pair (num 0) (num 0)) i z ∧ Stack P i z := by
  let d := pair (num 0 : M) (num 0)
  let Q : M → Prop := fun j => ∃ z, Reach f x d j z ∧ Stack P j z
  have dq : Definable Q := by
    change DP (fun e : Fin 1 → M => ∃ z, Reach f x d (e 0) z ∧ Stack P (e 0) z)
    apply dp_ex
    exact dp_and
      (app₂ (reach_def f x d) (dt_var 1) (dt_var 0))
      (app₂ (stack_def dp) (dt_var 1) (dt_var 0))
  apply induction_on (P := Q) i dq
  · refine ⟨d,fun _ h => h.1,?_⟩
    intro j hj
    rcases lt_succ.mp hj with h | e
    · exact (not_lt_zero j h).elim
    · subst j
      exact ⟨num 0,num 0,num 0,zero_add _,drops_start _,zero⟩
  · rintro j ⟨u,hr,hs⟩
    obtain ⟨w,g,ok⟩ := step j u hs
    exact ⟨pair w u,hr.step g,hs.step ok⟩

theorem Stack.top (h : Stack P i z) : ∃ w t, z = pair w t ∧ P i w := by
  obtain ⟨b,w,t,e,get,ok⟩ := h i (lt_succ_self _)
  have hb : b = num 0 := add_right_cancel (e.trans (zero_add i).symm)
  subst b
  exact ⟨w,t,(drops_zero.mp get).symm,ok⟩

end LTF.B.FromTape
