import LTF.A.ArithmeticNum

/-! Forcing orders, with stronger conditions on the left. All notions
of density refer only to stronger conditions in the given carrier. -/
namespace LTF.CHOICE.Lift

structure Order (P : Type) where
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r

variable {P : Type} {A : Order P} {p q r : P} {D E H : P → Prop}

def Order.Compatible (A : Order P) (p q : P) : Prop :=
  ∃ r, A.le r p ∧ A.le r q

def Order.DenseBelow (A : Order P) (p : P) (D : P → Prop) : Prop :=
  ∀ q, A.le q p → ∃ r, A.le r q ∧ D r

def Order.Open (A : Order P) (D : P → Prop) : Prop :=
  ∀ {p q}, A.le q p → D p → D q

def Order.Directed (A : Order P) (D : P → Prop) : Prop :=
  ∀ {p q}, D p → D q → ∃ r, D r ∧ A.le r p ∧ A.le r q

structure Filter (A : Order P) (H : P → Prop) : Prop where
  inhabited : ∃ p, H p
  up : ∀ {p q}, A.le p q → H p → H q
  directed : A.Directed H

theorem Filter.meet (h : Filter A H) (a : H p) (b : H q) :
    ∃ r, H r ∧ A.le r p ∧ A.le r q := h.directed a b

theorem Filter.three (h : Filter A H) (a : H p) (b : H q) (c : H r) :
    ∃ s, H s ∧ A.le s p ∧ A.le s q ∧ A.le s r := by
  obtain ⟨u,t,l,m⟩ := h.meet a b
  obtain ⟨v,e,i,j⟩ := h.meet t c
  exact ⟨v,e,A.trans i l,A.trans i m,j⟩

theorem Order.DenseBelow.restrict (h : A.DenseBelow p D) (l : A.le q p) :
    A.DenseBelow q D := fun _ i => h _ (A.trans i l)

theorem Order.DenseBelow.bind (h : A.DenseBelow p D)
    (a : ∀ q, A.le q p → D q → A.DenseBelow q E) : A.DenseBelow p E := by
  intro q l
  obtain ⟨r,m,d⟩ := h q l
  obtain ⟨s,n,e⟩ := a r (A.trans m l) d r (A.refl _)
  exact ⟨s,A.trans n m,e⟩

theorem Order.DenseBelow.inter (h : A.DenseBelow p D) (k : A.DenseBelow p E)
    (o : A.Open D) : A.DenseBelow p (fun q => D q ∧ E q) := by
  intro q l
  obtain ⟨r,m,d⟩ := h q l
  obtain ⟨s,n,e⟩ := k r (A.trans m l)
  exact ⟨s,A.trans n m,o n d,e⟩

/-- Ground interpretation of forcing a checked condition into the filter. -/
def Order.Ensures (A : Order P) (p q : P) : Prop :=
  A.DenseBelow p (fun r => A.le r q)

theorem Order.ensuresOfLe (h : A.le p q) : A.Ensures p q :=
  fun _ l => ⟨_,A.refl _,A.trans l h⟩

theorem Order.Ensures.trans (h : A.Ensures p q) (t : A.Ensures q r) : A.Ensures p r := by
  intro x l
  obtain ⟨y,m,k⟩ := h x l
  obtain ⟨z,n,d⟩ := t y k
  exact ⟨z,A.trans n m,d⟩

#print axioms Order.Ensures.trans
end LTF.CHOICE.Lift
