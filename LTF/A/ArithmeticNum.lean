import LTF.A.Arithmetic

/-! The numeral map is an initial embedding in every model of PA. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem num_add (i j : Nat) : (num (i+j) : M) = add (num i) (num j) := by
  exact (show add (num i) (num j) = (num (i+j) : M)
    from sound (n:=0) (M:=M) (Outer.addNum i j) Fin.elim0).symm

theorem num_mul (i j : Nat) : (num (i*j) : M) = mul (num i) (num j) := by
  exact (show mul (num i) (num j) = (num (i*j) : M)
    from sound (n:=0) (M:=M) (Outer.mulNum i j) Fin.elim0).symm

theorem num_pow (i j : Nat) : (num (i^j) : M) = pow (num i) (num j) := by
  exact (show pow (num i) (num j) = (num (i^j) : M)
    from sound (n:=0) (M:=M) (Outer.powNum i j) Fin.elim0).symm

theorem num_pair (i j : Nat) : (num (Code.cons i j) : M) = pair (num i) (num j) := by
  rw [Code.cons,num_mul,num_pow,num_add,num_mul]
  rfl

theorem num_inj {i j : Nat} : (num i : M) = num j ↔ i = j := by
  constructor
  · intro e
    exact Classical.byContradiction fun h =>
      (show (num i : M) ≠ num j from sound (n:=0) (M:=M) (Outer.neNum h) Fin.elim0) e
  · exact congrArg num

theorem num_lt {i j : Nat} : lt (num i : M) (num j) ↔ i < j := by
  constructor
  · intro e
    exact Classical.byContradiction fun h =>
      (show ¬lt (num i : M) (num j) from sound (n:=0) (M:=M) (Outer.nltNum h) Fin.elim0) e
  · exact fun e => sound (n:=0) (M:=M) (Outer.ltNum e) Fin.elim0

theorem lt_num_iff {x : M} {j : Nat} : lt x (num j) ↔ ∃ i, i < j ∧ x = num i := by
  constructor
  · induction j with
    | zero => exact fun h => False.elim (not_lt_zero _ h)
    | succ j ih =>
      rw [numeral, lt_succ]
      rintro (h|e)
      · obtain ⟨i,hi,he⟩ := ih h
        exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
      · exact ⟨j,Nat.lt_succ_self _,e⟩
  · rintro ⟨i,hi,rfl⟩
    exact num_lt.mpr hi

theorem node_inj {i j : Nat} {x y u v : M} (h : node i x y = node j u v) :
    i = j ∧ x = u ∧ y = v :=
  ⟨num_inj.mp (pair_inj h).1,pair_inj (pair_inj h).2⟩

end LTF.A.Model
