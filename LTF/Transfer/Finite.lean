import LTF.A.TapeJoin
import LTF.H.Digit
import LTF.A.TermUnique

/-! A positive rule has finite support at each application. Finite lists
index the premises of **one** rule application. The tape, its indices and
its length are all numbers in the ambient PA model. -/
namespace LTF.Transfer.Tapes
open LTF.A.Model
open LTF.A.Model.Sequence (Good Seen Prov Read Monotone)

variable {M : Type}
abbrev Test (M : Type) := (M → Prop) → Prop
abbrev Steps (M : Type) := (M → Prop) → M → Prop
def Covers (P : M → Prop) (l : List M) := ∀ x ∈ l, P x
def Supported (A : Test M) :=
  ∀ P, A P → ∃ l, Covers P l ∧ ∀ Q, Covers Q l → A Q

variable {A B : Test M}

theorem atom (x : M) : Supported (fun P => P x) := by
  intro P h
  refine ⟨[x],?_,fun Q c => c x (by simp)⟩
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact h

theorem fixed (p : Prop) : Supported (M := M) (fun _ => p) :=
  fun _ h => ⟨[],by simp [Covers],fun _ _ => h⟩

theorem both (a : Supported A) (b : Supported B) :
    Supported (fun P => A P ∧ B P) := by
  rintro P ⟨ha,hb⟩
  obtain ⟨l,hl,fa⟩ := a P ha
  obtain ⟨r,hr,fb⟩ := b P hb
  refine ⟨l ++ r,?_,fun Q c => ⟨fa Q ?_,fb Q ?_⟩⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (hl x) (hr x)
  · exact fun x hx => c x (List.mem_append_left _ hx)
  · exact fun x hx => c x (List.mem_append_right _ hx)

theorem either (a : Supported A) (b : Supported B) :
    Supported (fun P => A P ∨ B P) := by
  rintro P (h|h)
  · obtain ⟨l,c,f⟩ := a P h
    exact ⟨l,c,fun Q hq => .inl (f Q hq)⟩
  · obtain ⟨l,c,f⟩ := b P h
    exact ⟨l,c,fun Q hq => .inr (f Q hq)⟩

theorem witness {X : Type} {F : X → Test M}
    (h : ∀ x, Supported (F x)) : Supported (fun P => ∃ x, F x P) := by
  rintro P ⟨x,hx⟩
  obtain ⟨l,c,f⟩ := h x P hx
  exact ⟨l,c,fun Q hq => ⟨x,f Q hq⟩⟩

def Finitary (R : Steps M) := ∀ r, Supported (fun P => R P r)

variable {R U : Steps M}
theorem monotone (h : Finitary R) : Monotone R := by
  intro P Q f r hr
  obtain ⟨l,c,g⟩ := h r P hr
  exact g Q (fun x hx => f x (c x hx))

variable [Ops M] [IsPA M]

/-- Concatenate finite premise tapes with a common base larger than z. -/
theorem gather (m : Monotone R) (z : M) (l : List M) (h : Covers (Prov R) l) :
    ∃ b n c, Good R b n c ∧ lt z b ∧ Covers (Seen b c n) l := by
  induction l with
  | nil =>
    refine ⟨S (add (num 1) z),num 0,num 0,⟨lt_succ.mpr (le_add_right _ _),?_,?_⟩,
      lt_succ.mpr (le_add_left _ _),by simp [Covers]⟩
    · rw [pow_zero]
      exact zero_lt_one
    · exact fun i hi => (not_lt_zero i hi).elim
  | cons x xs ih =>
    obtain ⟨b,n,c,g,hz,seen⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨d,t,w,u,i,hi,_,rd⟩ := h x (by simp)
    obtain ⟨a,ga,fa⟩ := g.rebase m (le_add_right b d)
    obtain ⟨v,gv,fv⟩ := u.rebase m (le_add_left b d)
    obtain ⟨s,ok,left,right⟩ := ga.join gv m
    refine ⟨_,_,s,ok,lt_of_lt_of_le hz (le_add_right b d),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with e|hy
    · subst y
      exact right _ (fv _ ⟨i,hi,rd⟩)
    · exact left _ (fa _ (seen y hy))

theorem close (h : Finitary R) {z : M} (a : R (Prov R) z) : Prov R z := by
  obtain ⟨l,c,f⟩ := h z _ a
  obtain ⟨b,n,t,good,hz,haveAll⟩ := gather (monotone h) z l c
  exact good.finish (monotone h) hz (f _ haveAll)

/-- Induction inside PA, including for nonstandard input tapes. -/
theorem replaceRows (defU : Definable (Prov U))
    (m : Monotone R) (step : ∀ r, R (Prov U) r → Prov U r)
    {z : M} (tape : Prov R z) : Prov U z := by
  obtain ⟨b,n,c,good,i,hi,_,finalDigit⟩ := tape
  let C := fun j => lt j n → ∀ r, H.Digit b c j r → Prov U r
  have dc : Definable C := by
    have dd := H.digit_def b c
    unfold C Definable
    apply dp_imp
    · definable
    apply dp_all
    apply dp_imp
    · definable
    exact app₁ defU (dt_var 0)
  suffices current : C i from current hi _ finalDigit
  apply strong_induction_on i dc
  intro j ih hj r hr
  obtain ⟨s,hs,st⟩ := good.2.2 j hj
  have same : r = s := H.digit_unique hr hs
  subst s
  apply step
  refine m ?_ r st
  rintro y ⟨v,hv,rv⟩
  exact ih v hv (lt_trans hv hj) y rv

#print axioms close
#print axioms replaceRows
end LTF.Transfer.Tapes
