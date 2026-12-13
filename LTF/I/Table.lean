import LTF.A.Arithmetic
import LTF.I.Period

/-! Interpretation of the shared bounded table tests in arbitrary PA models. -/
namespace LTF.I.Tables
open LTF.A.Model
variable {M : Type} [Ops M]

def Cell (d c a b x : M) : Prop :=
  let B := S d
  let P := pow B (add b (mul d a))
  lt x B ∧ ∃ q, lt q (S c) ∧ ∃ r, lt r P ∧ c = add r (mul P (add x (mul B q)))

def Good (d c : M) : Prop :=
  (∀ a, lt a d → ∀ b, lt b d → ∃ x, lt x d ∧ Cell d c a b x) ∧
  (∀ a, lt a d → (lt (S a) d → Cell d c a (num 1) (S a)) ∧
    (S a = d → Cell d c a (num 1) (num 0))) ∧
  (∀ a, lt a d → ∀ b, lt b d → ∀ u, lt u d →
    ∃ x, lt x d ∧ ∃ y, lt y d ∧ ∃ z, lt z d ∧ ∃ w, lt w d ∧
      Cell d c b u x ∧ Cell d c a b y ∧ Cell d c a u z ∧
        Cell d c a x w ∧ Cell d c y z w)

def Diff (d c j : M) : Prop :=
  ∃ b, lt b d ∧ ∃ t, lt t d ∧ ∃ x, lt x d ∧ ∃ y, lt y d ∧
    (¬ add b j = t → add b j = add d t) ∧
    Cell d c (num 1) b x ∧ Cell d c (num 1) t y ∧ ¬ x = y

end LTF.I.Tables
