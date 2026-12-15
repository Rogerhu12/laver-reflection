import LTF.DESCENT.TrialAtoms

/-! Consequences of choosing all of the names on a common trial.
Equality of names in this interface means observational equality E.
The first cut serves as an upper bound for the first moved ordinal. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i a b c x y z q e f : M}

def shift (x : M) := pair (num 1) x
def first : M := pair (num 2) (num 0)
def lower : M := pair (num 3) (num 0)
def upper : M := shift lower
def graph : M := pair (num 4) (num 0)

def Mapped (e f : M) := ∀ i x, Lookup e i x →
  Lookup f i (shift x) ∨ (x = num 1 ∧ Lookup f i (num 1))

def Segment (F : M → Prop) (z : M) :=
  R F (num 1) z ∧
  (∀ x y, R F x y → R F y z → R F x z) ∧
  ∀ i q e, (∀ j x, Lookup e j x → R F x z) →
    ¬ F (pair (quant i q) e) → ∃ x f, R F x z ∧ Change e i x f ∧ ¬ F (pair q f)

def Two (F : M → Prop) (x y a : M) :=
  ∀ z, R F z a ↔ E F z x ∨ E F z y

def PairAt (F : M → Prop) (x y a : M) :=
  ∃ b c, Two F x x b ∧ Two F x y c ∧ Two F b c a

structure Common (D : M) (F : M → Prop) : Prop where
  defaultFixed : E F (shift (num 1)) (num 1)
  transfer : ∀ q e f, Mapped e f → (F (pair q e) ↔ F (pair q f))
  initial : Segment F first
  source : Segment F lower
  target : Segment F upper
  climbs : R F first (shift first)
  grows : R F lower upper
  orbit : ∃ A : M → M → Prop, Definable₂ A ∧ A (num 0) first ∧
    (∀ i x, lt i D → A i x → A (S i) (shift x)) ∧
    (∀ i x, le i D → A i x → R F x lower)
  total : ∀ x, R F x lower → ∃ a, R F a graph ∧ PairAt F x (shift x) a
  exactGraph : ∀ a, R F a graph → ∃ x, R F x lower ∧ PairAt F x (shift x) a

end LTF.TOPJOIN
