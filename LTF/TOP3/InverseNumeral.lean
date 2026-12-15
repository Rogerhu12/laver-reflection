import LTF.H6.Special

/-! T3-R. An internal numeral arising in the result of substitution
can have some of its successor symbols already present in the source
term. Count those against the source code and the rest against one
entry of the assignment. Both supports and all numbers are internal. -/
namespace LTF.TOP3.High.Inverse
open LTF.A.Model LTF.A.Model.Inst
variable {M : Type} [Ops M] [IsPA M] {a b s t k i y d x : M}

private theorem numeralRule (h : Inst.Valid a s) (u : Has s (num 0) i d y) :
    NS s i d y := by
  have g := h _ _ _ _ u
  simp [Step,num_inj] at g
  exact g

theorem termRule (h : Inst.Valid a s) (u : Has s (num 1) i d y) :
    TS a s i d y := by
  have g := h _ _ _ _ u
  simp [Step,num_inj] at g
  exact g

private theorem agree (f : Inst.Valid b s) (g : Inst.Valid a t)
    (u : Has s (num 0) k d y) (w : Has t (num 0) i d y) : k = i := by
  let P := fun j => ∀ z v, Has s (num 0) j d v → Has t (num 0) z d v → j = z
  have dp : Definable P := by
    unfold P Definable Has key
    repeat' first | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
                  | apply dp_eq | apply dp_imp | apply dp_all
  suffices h : P k from h i y u w
  apply strong_induction_on k dp
  intro j ih z v p q
  rcases numeralRule f p with ⟨rfl,rfl⟩ | ⟨j',v',rfl,rfl,p'⟩
  · have h := numeralRule g q
    simp [NS,node_eq] at h
    exact h.symm
  · have h := numeralRule g q
    rcases h with ⟨_,e⟩ | ⟨r,l,rfl,e,c⟩
    · cases (node_inj e).1
    obtain ⟨_,rfl,_⟩ := node_inj e
    exact congrArg S (ih j' (lt_succ_self _) r _ p' c)

private theorem param (f : Inst.Valid b s) (g : Inst.Valid a t)
    (p : Has s (num 0) k d y) (r : Has t (num 0) i d y) (q : Gets a x i) :
    lt k a := by
  obtain ⟨j,_,h⟩ := q
  rw [agree f g p r]
  exact lt_of_lt_of_le (fst_lt_pair i j) (lt_succ.mp h.2.1)

/-- The source may use a string of successors above a substituted
variable. Its length consumes that much of the source term code. -/
theorem numberBound (f : Inst.Valid b s) (g : Inst.Valid a t)
    (p : Has s (num 0) k d y) (q : Has t (num 1) x d y) :
    le k (add x a) := by
  let P := fun j => ∀ z v, Has s (num 0) j d v → Has t (num 1) z d v → le j (add z a)
  have dp : Definable P := by
    unfold P Definable Has key le
    repeat' first | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
                  | apply dt_add | apply dp_lt | apply dp_eq | apply dp_or
                  | apply dp_imp | apply dp_all
  suffices h : P k from h x y p q
  apply strong_induction_on k dp
  intro j ih z v r u
  rcases numeralRule f r with ⟨rfl,_⟩ | ⟨j',v',rfl,rfl,r'⟩
  · exact zero_le _
  rcases termRule g u with ⟨l,rfl,⟨_,e⟩|⟨_,m,_,read,h⟩⟩ |
    ⟨rfl,e⟩ | ⟨i',w,rfl,e,h⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩
  · cases (node_inj e).1
  · exact le_trans (le_of_lt (param f g r h read)) (le_add_left _ _)
  · cases (node_inj e).1
  · obtain ⟨_,rfl,_⟩ := node_inj e
    exact succ_le_of_lt (lt_of_le_of_lt (ih j' (lt_succ_self _) i' _ r' h)
      (add_lt_add_right (node_left ..) _))
  all_goals cases (node_inj e).1

#print axioms numberBound
end LTF.TOP3.High.Inverse
