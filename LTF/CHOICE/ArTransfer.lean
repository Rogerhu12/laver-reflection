import LTF.CHOICE.ArFormula

/-! Arithmetic truth for arbitrary internal trace lengths. The
compressed block and the two unbounded quantifiers have the same
invariant at each binder depth. -/
namespace LTF.CHOICE.Comparison
open LTF.A.Model LTF.DESCENT LTF.B.FromTape LTF.B.FromTape.Translate LTF.RULES
open LTF.B.FromTape.Translate.Arithmetic (Row Table Output decode)
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} (C : Comparison w v s)

def Correct (r : M) :=
  (∀ h a z f, r = H.pack 0 [h,a,z,f] → C.Term h z f) ∧
  (∀ h a f, r = H.pack 1 [h,a,f] → C.Formula h f) ∧
  (∀ h a f, r = H.pack 2 [h,a,f] → C.Formula h f)

theorem correctDef : Definable C.Correct := by
  unfold Definable Correct
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 4) (dt_pair (dt_const (num 0)) (dt_pair (dt_var 3)
        (dt_pair (dt_var 2) (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))))
    apply app₃ C.termDef <;> apply dt_var
  apply dp_and <;> apply dp_all <;> apply dp_all <;> apply dp_all <;> apply dp_imp
  · exact dp_eq (dt_var 3) (dt_pair (dt_const (num 1)) (dt_pair (dt_var 2)
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0))))))
  · apply app₂ C.formulaDef <;> apply dt_var
  · exact dp_eq (dt_var 3) (dt_pair (dt_const (num 2)) (dt_pair (dt_var 2)
      (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0))))))
  apply app₂ C.formulaDef <;> apply dt_var

private theorem peq {a b x y : M} : pair a b = pair x y ↔ a = x ∧ b = y :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩;rfl⟩

theorem rowStep {R : H.Prior M} {r : M} (step : Row R r)
    (ih : ∀ k xs, R k xs → C.Correct (H.pack k xs)) : C.Correct r := by
  have t (h a z f : M) (m : R 0 [h,a,z,f]) : C.Term h z f :=
    (ih _ _ m).1 h a z f rfl
  have p (h a f : M) (m : R 1 [h,a,f]) : C.Formula h f :=
    (ih _ _ m).2.1 h a f rfl
  have b (h a f : M) (m : R 2 [h,a,f]) : C.Formula h f :=
    (ih _ _ m).2.2 h a f rfl
  refine ⟨?_,?_,?_⟩
  · rintro h a z f rfl
    rcases step with k|k
    · exact termRow k.bound k.term t
    obtain ⟨_,_,_,e,_⟩ := k
    exact ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1)).elim
  · rintro h a f rfl
    rcases step with k|k
    · exact matRow k.matrix t p
    obtain ⟨i,u,v,e,g,j,m,l⟩ := k
    simp only [H.pack,List.foldr,peq] at e
    obtain ⟨_,rfl,rfl,rfl,_⟩ := e
    have a' := p _ _ _ m
    rcases l with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact a'.univ
    exact a'.exist
  rintro h a f rfl
  rcases step with k|k
  · obtain ⟨n,u,_,m|⟨j,g,_,m,rfl⟩⟩ := k.block
    · exact p _ _ _ m.2
    exact (b _ _ _ m).exist
  obtain ⟨_,_,_,e,_⟩ := k
  exact ((by decide : (2 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1)).elim

theorem trace {B c l : M} (rows : Table B c l) {k : Nat} {xs : List M}
    (seen : H.Seen B c l k xs) : C.Correct (H.pack k xs) := by
  let Q := fun i => lt i l → ∀ r, H.Digit B c i r → C.Correct r
  have d : Definable Q := by
    have a := H.digit_def B c
    have p := C.correctDef
    unfold Q Definable
    apply dp_imp
    · exact dp_lt (dt_var 0) (dt_const l)
    apply dp_all
    exact dp_imp (app₂ a (dt_var 1) (dt_var 0)) (app₁ p (dt_var 0))
  obtain ⟨i,m,t⟩ := seen
  suffices Q i from this m _ t
  apply strong_induction_on i d
  intro j ih n r f
  obtain ⟨u,h,g⟩ := rows j n
  rw [H.digit_unique f h]
  apply C.rowStep g
  rintro a ys ⟨v,k,e⟩
  exact ih v k (lt_trans k n) _ e

theorem output {f : M} (out : Output f) : C.Formula (num 0) f := by
  obtain ⟨_,_,_,a,rows,k|k⟩ := out
  · exact (C.trace rows k).2.1 _ a _ rfl
  exact (C.trace rows k).2.2 _ a _ rfl

include C in
theorem transfer {ρ : Fin 2 → M} (g : Tape.GraphAt ρ) (t : v.Valid (ρ 0)) :
    w.Valid (ρ 0) :=
  (C.output (decode ρ g)).closed t

#print axioms transfer
end LTF.CHOICE.Comparison
