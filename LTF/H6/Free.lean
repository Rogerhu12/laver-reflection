import LTF.H6.Propositional

/-! Partial decisions and Boolean completions.
Only atoms and universal nodes may be asserted in a certificate.
An undecided universal has one free truth value per code and environment.
Every occurrence of that same node is evaluated in the same completion.
The two assertion masks record positive and negative decisions separately.
-/
namespace LTF.H6.Free
open LTF.A.Model
open Diagonal (atom Lookup)
open Choice (Choices Next negCode)
open Assignment (Admissible)
variable {M : Type} [Ops M]

def Laws (k t : M) :=
  ∀ c, lt c k → ∀ a,
    (c = negCode a → (bit t c ↔ ¬ bit t a)) ∧
    (∀ d, c = atom 3 a d → (bit t c ↔ (bit t a → bit t d)))

def Compatible (p s k e t : M) :=
  Laws k t ∧ ∀ c, lt c k → (mark p c e → bit t c) ∧ (mark s c e → ¬ bit t c)

def Forces (p s c e : M) (P : Prop) :=
  ∀ t, Compatible p s (S c) e t → (bit t c ↔ P)

def Leaf (c : M) :=
  ∃ i j, c = atom 0 i j ∨ c = atom 1 i j ∨ c = atom 4 i j

def Asserts (p s c e : M) (P : Prop) :=
  (mark p c e → P) ∧ (mark s c e → ¬ P)

def Atoms (p s c e : M) :=
  ∀ i j x y, Lookup e i x → Lookup e j y →
    (c = atom 0 i j → Asserts p s c e (x = y)) ∧
    (c = atom 1 i j → Asserts p s c e (Names.mem x y))

def Binders (D : M → Prop) (W : Choices M) (b p s c e : M) :=
  ∀ i y, c = atom 4 i y →
    (mark p c e → ∀ x, (lt x b ∨ W i y e x) → D x →
      ∃ v, Next e i x v ∧ Forces p s y v True) ∧
    (mark s c e → ∃ x, D x ∧ W i y e x ∧
      ∃ v, Next e i x v ∧ Forces p s y v False)

def Row (D : M → Prop) (W : Choices M) (b p s c e : M) :=
  Leaf c ∧ Atoms p s c e ∧ Binders D W b p s c e

def Mask (D : M → Prop) (W : Choices M) (b p s : M) :=
  ∀ c e, mark p c e ∨ mark s c e → Row D W b p s c e

def Positive (D : M → Prop) (W : Choices M) (c e : M) :=
  ∀ b, ∃ p s, Mask D W b p s ∧ Forces p s c e True

def Negative (D : M → Prop) (W : Choices M) (c e : M) :=
  ∀ b, ∃ p s, Mask D W b p s ∧ Forces p s c e False

def Valid (D : M → Prop) (W : Choices M) (c : M) :=
  ∀ e, Admissible D e → Positive D W c e

variable [IsPA M] {p s e k l t c : M}

theorem Compatible.restrict (h : Compatible p s k e t) (a : le l k) :
    Compatible p s l e t :=
  ⟨fun c b => h.1 c (lt_of_lt_of_le b a),fun c b => h.2 c (lt_of_lt_of_le b a)⟩

theorem Compatible.atCode (h : Compatible p s k e t) (a : lt c k) :
    Compatible p s (S c) e t :=
  h.restrict (succ_le_of_lt a)

theorem Compatible.self (h : Compatible p s (S c) e t) :
    (mark p c e → bit t c) ∧ (mark s c e → ¬ bit t c) :=
  h.2 c (lt_succ_self c)

omit [IsPA M] in
theorem Compatible.neg {a : M} (h : Compatible p s k e t) (b : lt (negCode a) k) :
    bit t (negCode a) ↔ ¬ bit t a :=
  (h.1 _ b a).1 rfl

omit [IsPA M] in
theorem Compatible.imp {a d : M} (h : Compatible p s k e t) (b : lt (atom 3 a d) k) :
    bit t (atom 3 a d) ↔ (bit t a → bit t d) :=
  (h.1 _ b a).2 d rfl

theorem byPositive (h : mark p c e) : Forces p s c e True :=
  fun _ z => ⟨fun _ => trivial,fun _ => z.self.1 h⟩

theorem byNegative (h : mark s c e) : Forces p s c e False :=
  fun _ z => iff_of_false (z.self.2 h) id

end LTF.H6.Free
