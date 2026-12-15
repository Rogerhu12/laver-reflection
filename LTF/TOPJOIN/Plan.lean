import LTF.TOPJOIN.Interface

/-! The finite observations. Each implication is requested only
after its own addresses have been paid. The three auxiliary slots
of a graph event are determined by its input and direction. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i j n a b c x y z q e f : M}

def cost (D k n : M) :=
  add (add (mul (num 3) D) (num 20)) (mul (num 11) (add k (add (num 6) n)))

def witness (z a e : M) := pair (num 5) (pair z (pair a (address 1 (S e) z)))

def forward (x : M) := pair (num 6)
  (pair (num 0) (pair (shift x) (address 1 x lower)))
def backward (x : M) := pair (num 6)
  (pair (num 1) (pair x (address 1 x graph)))
def slotA (a : M) := pair (num 7) a
def slotB (a : M) := pair (num 8) a
def slotC (a : M) := pair (num 9) a

def Track (i x : M) := add (mul (num 3) x) (num 2) =
  mul (pow (num 4) i) (add (mul (num 3) first) (num 2))

def MapsAt (k : M) (F : M → Prop) :=
  (lt (address 0 (shift (num 1)) (num 1)) k → E F (shift (num 1)) (num 1)) ∧
  ∀ q e f, Mapped e f → lt (pair q e) k → lt (pair q f) k →
    (F (pair q e) ↔ F (pair q f))

def MemberAt (k : M) (F : M → Prop) (x y : M) :=
  lt (address 1 x y) k → R F x y

def ClosedAt (k : M) (F : M → Prop) (z : M) :=
  ∀ x y, lt (address 1 x y) k → lt (address 1 y z) k → lt (address 1 x z) k →
    R F x y → R F y z → R F x z

def TVAt (k : M) (F : M → Prop) (z : M) :=
  ∀ i q e a b f, a = pair (quant i q) e → b = witness z a e → lt b k →
    (∀ j x, Lookup e j x → R F x z) → ¬ F a →
    Change e i b f → MemberAt k F b z ∧ (lt (pair q f) k → ¬ F (pair q f))

def SegmentAt (k : M) (F : M → Prop) (z : M) :=
  MemberAt k F (num 1) z ∧ ClosedAt k F z ∧ TVAt k F z

def TwoAt (k : M) (F : M → Prop) (x y a : M) :=
  ∀ z, lt (address 1 z a) k → lt (address 0 z x) k → lt (address 0 z y) k →
    (R F z a ↔ E F z x ∨ E F z y)

def PairObs (k : M) (F : M → Prop) (x y a b c : M) :=
  TwoAt k F x x b ∧ TwoAt k F x y c ∧ TwoAt k F b c a

def StoreAt (k : M) (F : M → Prop) :=
  ∀ x a, a = forward x → lt a k → lt (address 1 x lower) k → R F x lower →
    MemberAt k F (slotC a) graph ∧
    PairObs k F x (shift x) (slotC a) (slotA a) (slotB a)

def ReadAt (k : M) (F : M → Prop) :=
  ∀ x a, a = backward x → lt a k → lt (address 1 x graph) k → R F x graph →
    lt (shift (slotA a)) k →
    MemberAt k F (slotA a) lower ∧
    PairObs k F (slotA a) (shift (slotA a)) x (slotB a) (slotC a)

def MovesAt (D k : M) (F : M → Prop) :=
  MemberAt k F first (shift first) ∧ MemberAt k F lower upper ∧
  ∀ i x, le i D → Track i x → MemberAt k F x lower

def Marks (D k : M) (F : M → Prop) :=
  MapsAt k F ∧ SegmentAt k F first ∧ SegmentAt k F lower ∧ SegmentAt k F upper ∧
  MovesAt D k F ∧ StoreAt k F ∧ ReadAt k F

end LTF.TOPJOIN
