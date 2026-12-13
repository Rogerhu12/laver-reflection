import LTF.A.Comprehension

/-! Digit and trace relations in arbitrary models of arithmetic. -/
namespace LTF.A.Model.Sequence
variable {M : Type} [Ops M]

def Read (B c i v : M) : Prop :=
  lt v B ∧ ∃ q, lt q (S c) ∧ ∃ r, lt r (pow B i) ∧
    c = add r (mul (pow B i) (add v (mul B q)))

def Seen (B c i r : M) : Prop := ∃ j, lt j i ∧ Read B c j r

def Good (R : (M → Prop) → M → Prop) (B l c : M) : Prop :=
  lt (num 1) B ∧ lt c (pow B l) ∧
  ∀ i, lt i l → ∃ r, Read B c i r ∧ R (Seen B c i) r

def Prov (R : (M → Prop) → M → Prop) (r : M) : Prop :=
  ∃ B l c, Good R B l c ∧ ∃ i, lt i l ∧ S i = l ∧ Read B c i r

def Monotone (R : (M → Prop) → M → Prop) : Prop :=
  ∀ {P Q : M → Prop}, (∀ x, P x → Q x) → ∀ z, R P z → R Q z

end LTF.A.Model.Sequence
