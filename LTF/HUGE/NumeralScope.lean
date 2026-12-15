import LTF.HUGE.Formation

/-! A numeral on an arbitrary internal tape has just the indicated
free variable. The induction here is over the internal order. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Prov)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (monotone)
variable {M : Type} [Ops M] [IsPA M] {I : SchemeData M} {m x p : M}

private theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem numeralLast (h : NumeralAt I m x p) :
    Numeral (refs (Prov (row I))) m x p := by
  have v := lastRule (monotone (finite I)) h
  simp [row, initial, H.pack, pair_eq, num_inj] at v
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,t⟩ := v
  exact t

theorem numeralPrevious {n : M} (h : NumeralAt I (S n) x p) :
    ∃ y a, add x y = num 1 ∧ NumeralAt I n y a ∧ p = advance y x a := by
  rcases (numeralLast h).2 with ⟨e,_⟩ | ⟨j,y,a,e,w,r,s⟩
  · exact (succ_ne_zero n e).elim
  have eq := succ_inj e
  subst j
  exact ⟨y,a,w,r,s⟩

omit [IsPA M] in
private theorem predicate (d : Definable (Prov (row I))) :
    Definable (fun m => ∀ x p, NumeralAt I m x p → Unary I x p) := by
  unfold Definable Unary Typed Clear NumeralAt
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₁ d
    unfold H.pack
    simp only [List.foldr]
    definable
  apply dp_and
  · apply dp_and
    · apply dp_all
      apply dp_imp
      · definable
      apply app₁ d
      unfold H.pack
      simp only [List.foldr]
      definable
    apply dp_all
    apply app₁ d
    unfold H.pack
    simp only [List.foldr]
    definable
  apply dp_all
  apply dp_imp
  · definable
  apply app₁ d
  unfold H.pack
  simp only [List.foldr]
  definable

theorem numeralUnary (d : Definable (Prov (row I))) (h : NumeralAt I m x p) :
    Unary I x p := by
  suffices all : ∀ x p, NumeralAt I m x p → Unary I x p from all _ _ h
  apply induction_on (P := fun k => ∀ y a, NumeralAt I k y a → Unary I y a) m (predicate d)
  · intro y a r
    rcases (numeralLast r).2 with ⟨_,rfl⟩ | ⟨j,_,_,eq,_⟩
    · exact unaryZero I y
    · exact (succ_ne_zero j eq.symm).elim
  intro n ih y a r
  obtain ⟨z,b,_,prev,rfl⟩ := numeralPrevious r
  exact (ih z b prev).next y

#print axioms numeralUnary
end LTF.HUGE.Rows
