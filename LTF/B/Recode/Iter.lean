import LTF.B.Recode.Transfer
import LTF.B.HeadGraph

/-! A forward invariant on the graph of an internal iteration, and
its contrapositive for a reverse scan. Only the state is bounded, not
the number of times the program is run. -/
namespace LTF.B.Recode
open LTF.A.Model
open HeadCheck (Runs runPrim runComp tlOf sndOf table)

variable {M : Type} [Ops M] [IsPA M]
variable {a b f : Raw.A} {x y d : M}

theorem iterClosed {P : M → Prop} (dp : Definable P)
    (bound : M) (small : ∀ z, P z → lt z bound)
    (init : ∀ u, Runs a x u → P u)
    (step : ∀ z w, P z → Runs f z w → P w)
    (h : Runs (.iter f a b) x y) : P y := by
  obtain ⟨u,hu,k,_,hrec⟩ := runPrim h
  have dq : Definable (fun j : M => ∃ i z, j = pair i z ∧ P z) := by
    unfold pair S
    definable
  obtain ⟨s,put,get⟩ := table dq (pair (S (S k)) bound)
  have read (i z : M) (hz : A.Model.mark s i z) : P z := by
    obtain ⟨j,v,e,hv⟩ := get _ hz
    exact (pair_inj e).2.symm ▸ hv
  have write (i z : M) (hi : lt i (S (S k))) (hz : P z) : A.Model.mark s i z :=
    put _ (pair_lt_pair hi (small z hz)) ⟨i,z,rfl,hz⟩
  refine read k y (hrec s ⟨write _ _ (zero_lt_succ _) (init u hu),?_⟩)
  rintro i ⟨t,ht⟩ z w hz hw
  obtain ⟨v,hv,hw'⟩ := runComp hw
  have ev : v = z := tlOf (fun _ hh => sndOf hh) hv
  subst v
  refine write _ _ ?_ (step z w (read _ _ hz) hw')
  apply succ_lt_succ
  apply lt_succ.mpr
  rw [ht]
  exact le_add_right _ _

theorem iterBack {P : M → Prop} (dp : Definable P)
    (init : ∀ u, Runs a x u → u = d)
    (down : ∀ z w : M, Runs f z w → le w z)
    (step : ∀ z w, Runs f z w → P w → P z)
    (h : Runs (.iter f a b) x y) (out : P y) : P d := by
  apply Classical.byContradiction
  intro bad
  let Q := fun z => lt z (S d) ∧ ¬ P z
  have dq : Definable Q := by
    unfold Q S
    definable
  have start (u : M) (hu : Runs a x u) : Q u := by
    rw [init u hu]
    exact ⟨lt_succ_self _,bad⟩
  have keep (z w : M) (hz : Q z) (hw : Runs f z w) : Q w :=
    ⟨lt_of_le_of_lt (down z w hw) hz.1,fun ok => hz.2 (step z w hw ok)⟩
  exact (iterClosed dq (S d) (fun _ hz => hz.1) start keep h).2 out

end LTF.B.Recode
