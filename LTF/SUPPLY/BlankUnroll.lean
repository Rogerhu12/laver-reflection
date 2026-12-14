import LTF.SUPPLY.BlankLength
import LTF.H6.OpenBinder
import LTF.H6.NaturalRead

/-! Opening an arbitrary internal number of existential binders.
The lists of names and values grow together and retain their suffix. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith LTF.A.Model
open LTF.H6.Binders (State Number TrialAt Across)
open LTF.H6.History (beta)

variable {M : Type} [Ops M] [IsPA M]

def Numerical (e a d : M) : Prop :=
  Drops e d (num 0) ∧ Drops a d (num 0) ∧
    ∀ j, lt j d → ∀ x y, Gets e j x → Gets a j y → x = beta y

theorem numericalNil : Numerical (num 0 : M) (num 0) (num 0) :=
  ⟨drops_start _,drops_start _,fun j h => (not_lt_zero j h).elim⟩

private theorem getTail {a x j y : M} (h : Gets (pair x a) (S j) y) :
    Gets a j y := by
  obtain ⟨b,_,drop⟩ := h
  have d := drops_cons_iff.mp drop
  exact ⟨b,lt_of_lt_of_le (snd_lt_pair _ _) (lt_succ.mp d.2.1),d⟩

theorem Numerical.append {e a d : M} (h : Numerical e a d) (v : M) :
    Numerical (pair (beta v) e) (pair v a) (S d) := by
  refine ⟨drops_next _ h.1,drops_next _ h.2.1,?_⟩
  intro j hj x y hx hy
  rcases zero_or_succ j with rfl | ⟨k,rfl⟩
  · have ex : x = beta v := gets_unique hx (gets_first _ _)
    have ey : y = v := gets_unique hy (gets_first _ _)
    rw [ex,ey]
  · exact h.2.2 k (lt_of_lt_of_le (lt_succ_self _) (lt_succ.mp hj))
      x y (getTail hx) (getTail hy)

private theorem numericalDef :
    Definable₄ (fun e a d (_ : M) => Numerical e a d) := by
  unfold Definable₄ Numerical Gets beta H6.Names.ord
  repeat' first
    | apply H.dp_drops
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dp_eq
    | apply dp_lt
    | apply dt_pair
    | apply dt_mul
    | apply dt_var
    | apply dt_const

private theorem dpNumerical {n : Nat} {e a d : (Fin n → M) → M}
    (he : DT e) (ha : DT a) (hd : DT d) :
    DP (fun σ => Numerical (e σ) (a σ) (d σ)) :=
  app₄ numericalDef he ha hd (dt_const (num 0))

private theorem stateDef (ρ : Fin 5 → M) : Definable₂ (State ρ) := by
  have eq : State ρ = fun e k => sat (ext e (ext k ρ)) H6.block.continuation := by
    funext e k
    exact propext (H6.Binders.stateAt ρ e k).symm
  rw [eq]
  unfold Definable₂
  apply Cutoff.dp_sat
  intro j
  refine Fin.cases (dt_var 0) (fun j => ?_) j
  exact Fin.cases (dt_var 1) (fun j => dt_const (ρ j)) j

private theorem dropOneMore {z k a v : M} (h : Drops z k (pair v a)) :
    Drops z (S k) a := by
  have p : le (pair v a) z := lt_succ.mp h.2.1
  have hk : lt k z :=
    lt_of_lt_of_le (lt_add_of_pos_right k (pair_pos v a)) (drops_budget h)
  exact drops_step hk (lt_of_lt_of_le (fst_lt_pair v a) p)
    (lt_of_lt_of_le (snd_lt_pair v a) p) p h

theorem stateLength {ρ : Fin 5 → M} {e a d k : M}
    (trial : ∃ u, TrialAt ρ u) (h : Numerical e a d) (s : State ρ e k) :
    ρ 1 = add k d := by
  obtain ⟨b,c,l,p,_,_,len,_,real⟩ := s
  obtain ⟨u,hu⟩ := trial
  obtain ⟨v,bind,_,_⟩ := real u hu
  have eq := H.length_unique bind.1 h.1
  rw [eq] at len
  exact len

/-- Induction is in an arbitrary PA model and ranges over its own
count k. Both original lists remain parameters of the induction. -/
theorem unroll (ρ : Fin 5 → M) (trial : ∃ u, TrialAt ρ u) (k : M) :
    ∀ e a d, Numerical e a d → State ρ e k →
      ∃ f z, State ρ f (num 0) ∧ Numerical f z (add k d) ∧ Drops z k a := by
  let P := fun k : M => ∀ e a d, Numerical e a d → State ρ e k →
    ∃ f z, State ρ f (num 0) ∧ Numerical f z (add k d) ∧ Drops z k a
  have sd : Definable₂ (State ρ) := stateDef ρ
  have dp : Definable P := by
    unfold P Definable
    repeat' first
      | apply dpNumerical
      | apply app₂ sd
      | apply H.dp_drops
      | apply dp_and
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
      | apply dt_add
      | apply dt_var
      | apply dt_const
  change P k
  apply induction_on k dp
  · intro e a d hn hs
    refine ⟨e,a,hs,?_,drops_start _⟩
    rw [zero_add]
    exact hn
  · intro j ih e a d hn hs
    obtain ⟨x,nx,child⟩ := H6.Binders.step hs
    obtain ⟨u,hu⟩ := trial
    obtain ⟨v,hx⟩ := H6.Binders.numeralOf (nx u hu)
    subst x
    obtain ⟨f,z,final,numeric,tail⟩ :=
      ih (pair (beta v) e) (pair v a) (S d) (hn.append v) child
    refine ⟨f,z,final,?_,dropOneMore tail⟩
    rwa [add_succ,← succ_add] at numeric

theorem finish {ρ : Fin 5 → M} {e a d k : M}
    (trial : ∃ u, TrialAt ρ u) (numeric : Numerical e a d) (state : State ρ e k) :
    ∃ f z, State ρ f (num 0) ∧ Numerical f z (ρ 1) ∧ Drops z k a := by
  have len := stateLength trial numeric state
  rw [len]
  exact unroll ρ trial k e a d numeric state

#print axioms Numerical.append
#print axioms unroll
#print axioms finish
end LTF.SUPPLY.Blank
