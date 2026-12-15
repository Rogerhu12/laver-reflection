import LTF.DESCENT.DigitForwardPair

/-! The finite graph assertion checks three paid membership addresses.
Separating the two ordered pairs keeps the defining formula small. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.RULES.LongTrial.Number
open LTF.TOPJOIN (Two TwoAt tracedTwo)
open Trial (R E address)
open LTF.TOP2.Branch (Traced)
variable {M : Type} [Ops M] [IsPA M] {V : M → Prop}

def DoubleAt (k : M) (V : M → Prop) :=
  ∀ i j, TwoAt k V i j (couple i j)

def GraphAt (k : M) (V : M → Prop) :=
  ∀ tag i j a r q, le tag (num 2) → a = ordered i j → r = witness (op tag i j) →
    q = ordered a r → lt (address 1 i block) k → lt (address 1 j block) k →
    lt (address 1 q (graphSlot tag)) k →
    R V i block → R V j block → R V q (graphSlot tag)

def Forward (k : M) (V : M → Prop) := DoubleAt k V ∧ GraphAt k V

theorem doubleAtDef : Definable₂ (fun k u : M => DoubleAt k (bit u)) := by
  unfold Definable₂ DoubleAt TwoAt couple doubleSlot R E address
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_iff
    | apply dp_or
    | apply dp_lt
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem dtOrdered {N : Nat} {a b : (Fin N → M) → M}
    (p : DT a) (q : DT b) : DT (fun e => ordered (a e) (b e)) := by
  unfold ordered couple doubleSlot
  repeat' first
    | exact p
    | exact q
    | apply dt_pair
    | apply dt_const

theorem graphAtDef : Definable₂ (fun k u : M => GraphAt k (bit u)) := by
  unfold Definable₂ GraphAt graphSlot witness op R address le
  repeat' first
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dtOrdered
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem forwardDef : Definable₂ (fun k u : M => Forward k (bit u)) :=
  dp_and doubleAtDef graphAtDef

theorem tracedForward (h : Traced V Forward) :
    (∀ i j, Two V i j (couple i j)) ∧
    ∀ tag i j, le tag (num 2) → R V i block → R V j block →
      R V (ordered (ordered i j) (witness (op tag i j))) (graphSlot tag) := by
  constructor
  · intro i j
    exact tracedTwo (h.map (fun _ _ t => t.1 i j))
  intro tag i j t a b
  let q := ordered (ordered i j) (witness (op tag i j))
  obtain ⟨k,U,d,l,m,n,x,y,z⟩ := h.three (address 1 i block) (address 1 j block)
    (address 1 q (graphSlot tag))
  exact z.mpr (d.2 tag i j _ _ q t rfl rfl rfl l m n (x.mp a) (y.mp b))

#print axioms forwardDef
#print axioms tracedForward
end LTF.DESCENT.Digit
