import LTF.H.Rows
import LTF.B.FromTape.SourceRows

/-! Extract the dependency graph of an independent translation.
All terms, depths, witness counts, and row addresses are elements of M.
The source output is kept at each reference. This projection forgets
the specific implementation of the set templates on the source side. -/
namespace LTF.B.FromTape.Translate
open LTF.A.Model
open LTF.H (Seen Digit Prior)

variable {M : Type} [Ops M]

def ValRow (R : Prior M) (h t z : M) : Prop :=
  (∃ i j, t = A.Model.node 0 i (num 0) ∧ S (add i j) = h) ∨
  t = A.Model.node 1 (num 0) (num 0) ∨
  (∃ u g, t = A.Model.node 2 u (num 0) ∧ R 0 [h,u,S z,g]) ∨
  (∃ u v g l, R 0 [h,u,S z,g] ∧ R 0 [h,v,S (S z),l] ∧
    (t = A.Model.node 3 u v ∨ t = A.Model.node 4 u v ∨ t = A.Model.node 5 u v))

def MatRow (R : Prior M) (h p f : M) : Prop :=
  (p = A.Model.node 10 (num 0) (num 0) ∧ f = Source.negS (Source.allS h (Source.equal h h))) ∨
  (∃ u v g l,
    (R 0 [h,u,h,g] ∧ R 0 [h,v,S h,l] ∧ (p = A.Model.node 6 u v ∨ p = A.Model.node 7 u v)) ∨
    (R 1 [h,u,g] ∧ R 1 [h,v,l] ∧ ((p = A.Model.node 8 u v ∧ f = Source.impS g l) ∨
      (p = A.Model.node 9 u v ∧ f = Source.andS g l))) ∨
    (R 0 [h,u,S h,g] ∧ R 1 [S h,v,l] ∧ (p = A.Model.node 11 u v ∨ p = A.Model.node 12 u v)))

def BlockRow (R : Prior M) (h b f : M) : Prop :=
  ∃ k p, b = pair k p ∧ ((k = num 0 ∧ R 1 [h,p,f]) ∨
    ∃ j g, k = S j ∧ R 2 [S h,pair j p,g] ∧ ∃ z, f = Source.exS h (Source.andS z g))

def Step (R : Prior M) (r : M) : Prop :=
  (∃ h t z f, r = H.pack 0 [h,t,z,f] ∧ ValRow R h t z) ∨
  (∃ h p f, r = H.pack 1 [h,p,f] ∧ MatRow R h p f) ∨
  (∃ h b f, r = H.pack 2 [h,b,f] ∧ BlockRow R h b f)

def Checked (B c l : M) := ∀ i, lt i l → ∃ r, Digit B c i r ∧ Step (Seen B c i) r

theorem Checked.induct [IsPA M] {B c l : M} (tape : Checked B c l)
    {P : M → Prop} (dp : Definable P)
    (step : ∀ (R : Prior M) (r : M), Step R r →
      (∀ k xs, R k xs → P (H.pack k xs)) → P r)
    {k : Nat} {xs : List M} (seen : Seen B c l k xs) : P (H.pack k xs) := by
  let Q := fun i => lt i l → ∀ r, Digit B c i r → P r
  have dQ : Definable Q := by
    have hd := H.digit_def B c
    unfold Q
    definable
  obtain ⟨i,hi,dr⟩ := seen
  suffices g : Q i from g hi _ dr
  apply strong_induction_on i dQ
  intro j ih hj r hr
  obtain ⟨s,hs,h⟩ := tape j hj
  rw [H.digit_unique hr hs]
  apply step _ _ h
  rintro k ys ⟨m,hm,hread⟩
  exact ih m hm (lt_trans hm hj) _ hread

section
variable [IsPA M] {R : Prior M} {h t z f : M}

private theorem pair_eq {x y z w : M} : pair x y = pair z w ↔ x = z ∧ y = w :=
  ⟨pair_inj, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem Step.term (e : Step R (H.pack 0 [h,t,z,f])) : ValRow R h t z := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.matrix (e : Step R (H.pack 1 [h,t,f])) : MatRow R h t f := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩ := e
  exact st

theorem Step.block (e : Step R (H.pack 2 [h,t,f])) : BlockRow R h t f := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,⟨rfl,rfl,rfl⟩,st⟩ := e
  exact st

end

end LTF.B.FromTape.Translate
