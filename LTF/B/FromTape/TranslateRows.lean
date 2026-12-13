import LTF.H.Rows
import LTF.B.FromTape.Graph

/-! Extract the dependency graph of an independent translation.
All terms, depths, witness counts, and row addresses are elements of M.
Every case records the actual set formula and all earlier premises. -/
namespace LTF.B.FromTape.Translate
open LTF.A.Model
open LTF.H (Seen Digit Prior)

variable {M : Type} [Ops M]

def emptyAt (x : M) := Source.allS (S x) (Source.negS (Source.member (S x) x))

def atom (h g k : M) (R : M → M → M) :=
  Source.exS h (Source.exS (S h) (Source.andS g (Source.andS k (R h (S h)))))

def ValRow (R : Prior M) (h t z f : M) : Prop :=
  (∃ i j, t = A.Model.node 0 i (num 0) ∧ S (add i j) = h ∧ f = Source.equal z j) ∨
  (t = A.Model.node 1 (num 0) (num 0) ∧ f = emptyAt z) ∨
  (∃ u g, t = A.Model.node 2 u (num 0) ∧ R 0 [h,u,S z,g] ∧ f = Graph.nextValue z g) ∨
  (∃ u v g l, R 0 [h,u,S z,g] ∧ R 0 [h,v,S (S z),l] ∧
    ((t = A.Model.node 3 u v ∧ f = Graph.binaryValue Graph.addZ z g l) ∨
     (t = A.Model.node 4 u v ∧ f = Graph.binaryValue Graph.mulZ z g l) ∨
     (t = A.Model.node 5 u v ∧ f = Graph.binaryValue Graph.powZ z g l)))

def MatRow (R : Prior M) (h p f : M) : Prop :=
  (p = A.Model.node 10 (num 0) (num 0) ∧ f = Source.negS (Source.allS h (Source.equal h h))) ∨
  (∃ u v g l,
    (R 0 [h,u,h,g] ∧ R 0 [h,v,S h,l] ∧
      ((p = A.Model.node 6 u v ∧ f = atom h g l Source.equal) ∨
       (p = A.Model.node 7 u v ∧ f = atom h g l Source.member))) ∨
    (R 1 [h,u,g] ∧ R 1 [h,v,l] ∧ ((p = A.Model.node 8 u v ∧ f = Source.impS g l) ∨
      (p = A.Model.node 9 u v ∧ f = Source.andS g l))) ∨
    (R 0 [h,u,S h,g] ∧ R 1 [S h,v,l] ∧
      ((p = A.Model.node 11 u v ∧ f = Graph.univ h g l) ∨
       (p = A.Model.node 12 u v ∧ f = Graph.exist h g l))))

def BlockRow (R : Prior M) (h b f : M) : Prop :=
  ∃ k p, b = pair k p ∧ ((k = num 0 ∧ R 1 [h,p,f]) ∨
    ∃ j g, k = S j ∧ R 2 [S h,pair j p,g] ∧ f = Graph.binder h g)

def Step (R : Prior M) (r : M) : Prop :=
  (∃ h t z f, r = H.pack 0 [h,t,z,f] ∧ (¬ lt z h) ∧ ValRow R h t z f) ∨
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

theorem Step.term (e : Step R (H.pack 0 [h,t,z,f])) : ValRow R h t z f := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,_,st⟩ := e
  exact st

theorem Step.bound (e : Step R (H.pack 0 [h,t,z,f])) : ¬ lt z h := by
  simp [Step, H.pack, pair_eq, num_inj] at e
  obtain ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,hz,_⟩ := e
  exact hz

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
