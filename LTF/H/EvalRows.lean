import LTF.H.Rows

/-! The four evaluation rules in a model. Quantification over a bounded
interval, including the search for earlier results, stays internal. -/
namespace LTF.H
open LTF.A.Model

variable {M : Type} [Ops M]

def BitResult (v : M) (P : Prop) := (v = num 0 ∨ v = num 1) ∧ (v = num 1 ↔ P)

def EvalTerm (R : Prior M) (a t v : M) : Prop :=
  (∃ i, t = node 0 i (num 0) ∧ ∃ s, R 0 [a,i,pair v s]) ∨
  (t = node 1 (num 0) (num 0) ∧ v = num 0) ∨
  (∃ x u, t = node 2 x (num 0) ∧ R 1 [a,x,u] ∧ v = S u) ∨
  (∃ x y u w, R 1 [a,x,u] ∧ R 1 [a,y,w] ∧
    ((t = node 3 x y ∧ v = add u w) ∨ (t = node 4 x y ∧ v = mul u w) ∨
      (t = node 5 x y ∧ v = pow u w)))

def EvalBd (R : Prior M) (a p v : M) : Prop :=
  (p = node 10 (num 0) (num 0) ∧ v = num 0) ∨
  (∃ x y u w,
    (R 1 [a,x,u] ∧ R 1 [a,y,w] ∧
      ((p = node 6 x y ∧ BitResult v (u = w)) ∨ (p = node 7 x y ∧ BitResult v (lt u w)))) ∨
    (R 2 [a,x,u] ∧ R 2 [a,y,w] ∧
      ((p = node 8 x y ∧ BitResult v (u = num 1 → w = num 1)) ∨
       (p = node 9 x y ∧ BitResult v (u = num 1 ∧ w = num 1))))) ∨
  (∃ t q l, R 1 [a,t,l] ∧
    (∀ i, lt i l → R 2 [pair i a,q,num 1] ∨ R 2 [pair i a,q,num 0]) ∧
    ((p = node 11 t q ∧ BitResult v (∀ i, lt i l → R 2 [pair i a,q,num 1])) ∨
     (p = node 12 t q ∧ BitResult v (∃ i, lt i l ∧ R 2 [pair i a,q,num 1]))))

def EvalStep (R : Prior M) (r : M) : Prop :=
  (∃ a i s, r = pack 0 [a,i,s] ∧ DropStep R a i s) ∨
  (∃ a t v, r = pack 1 [a,t,v] ∧ EvalTerm R a t v) ∨
  (∃ a p v, r = pack 2 [a,p,v] ∧ EvalBd R a p v) ∨
  (∃ b a, r = pack 3 [b,a] ∧ ∃ k p z, b = pair k p ∧ R 0 [z,k,a] ∧ R 2 [z,p,num 1])

def Run (B c n : M) : Prop :=
  lt c (pow B n) ∧ ∀ i, lt i n → ∃ r, Digit B c i r ∧ EvalStep (Seen B c i) r

def TraceEval (b a : M) : Prop :=
  ∃ B c n, lt (num 1) B ∧ Run B c (S n) ∧ Digit B c n (pack 3 [b,a])

variable [IsPA M] {R : Prior M} {a i t x y : M}

private theorem pair_iff {u v j k : M} : pair u v = pair j k ↔ u = j ∧ v = k :=
  ⟨pair_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem EvalStep.drop (st : EvalStep R (pack 0 [a,i,t])) :
    DropStep R a i t := by
  simp [EvalStep,pack,pair_iff,num_inj] at st
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ := st
  exact h

theorem EvalStep.term (st : EvalStep R (pack 1 [a,i,t])) :
    EvalTerm R a i t := by
  simp [EvalStep,pack,pair_iff,num_inj] at st
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ := st
  exact h

theorem EvalStep.bd (st : EvalStep R (pack 2 [a,i,t])) :
    EvalBd R a i t := by
  simp [EvalStep,pack,pair_iff,num_inj] at st
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩ := st
  exact h

theorem EvalStep.root (st : EvalStep R (pack 3 [a,i])) :
    ∃ k p z, a = pair k p ∧ R 0 [z,k,i] ∧ R 2 [z,p,num 1] := by
  simp [EvalStep,pack,pair_iff,num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,h⟩ := st
  obtain ⟨k,p,hb,z,hd,hv⟩ := h
  exact ⟨k,p,z,hb,hd,hv⟩

/-- Prove a definable invariant of each digit even when the length is nonstandard. -/
theorem Run.induct {B c n : M} (run : Run B c n)
    {P : M → Prop} (dp : Definable P)
    (step : ∀ (R : Prior M) (r : M), EvalStep R r →
      (∀ k xs, R k xs → P (pack k xs)) → P r)
    {k : Nat} {xs : List M} (seen : Seen B c n k xs) : P (pack k xs) := by
  let Q := fun j => lt j n → ∀ r, Digit B c j r → P r
  have dq : Definable Q := by
    have dd := digit_def B c
    unfold Q
    definable
  obtain ⟨i,hi,hd⟩ := seen
  suffices q : Q i from q hi _ hd
  apply strong_induction_on i dq
  intro j ih hj r dr
  obtain ⟨r',dr',st⟩ := run.2 j hj
  have eq := digit_unique dr dr'
  subst r'
  apply step _ _ st
  rintro k' ys ⟨m,hm,dm⟩
  exact ih m hm (lt_trans hm hj) _ dm

end LTF.H
