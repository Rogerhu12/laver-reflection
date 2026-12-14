import LTF.I.Parallel
import LTF.I.InternalBinder
import LTF.I.PrefixPA

/-! The target operations below are values of the same terms as in
Translate.program, with the same local binders and names. -/
namespace LTF.I.Translate.Internal
open A.Model Source PAInd
open Laver.Arith (Term Form Proof Context)
open B.Internal
variable {M : Type} [Ops M]

def high (i : M) := add i (num 3)
def unary (k : Nat) (p : M) := pair (num k) (pair p (num 0))
def bin (k : Nat) (p q : M) := pair (num k) (pair p (pair q (num 0)))
def conj (p q : M) := unary 2 (bin 3 p (unary 2 q))
def someAt (x p : M) := unary 2 (bin 4 x (unary 2 p))
def loc (i : Nat) (x p : M) := someAt (num i) (conj (bin 0 (num i) x) p)
def natural (x : M) := loc 0 x (num (B.ArithGraph.natural (m := 1) 0).body.code)
def emptyAt (z : M) := loc 0 z (num (B.nm 0 0).code)
def succAt (j z p : M) :=
  someAt (high j) (conj p (loc 0 (high j) (loc 1 z (num (B.succAt 0 1).code))))
def twoAt (j p q r : M) :=
  someAt (high j) (someAt (high (S j)) (conj p (conj q r)))
def opAt (g : B.ArithGraph.Ternary) (j z p q : M) :=
  twoAt j p q (loc 0 (high j) (loc 1 (high (S j))
    (loc 2 z (num (g (j := 3) 0 1 2).body.code))))
def relationAt (k : Nat) (d p q : M) := twoAt d p q (bin k (high d) (high (S d)))
def botCode (M : Type) [Ops M] : M := unary 2 (bin 4 (num 0) (bin 0 (num 0) (num 0)))
def guardAt (d : M) := conj (natural (high d)) (bin 1 (high d) (high (S d)))
def allAt (d p q : M) := someAt (high (S d)) (conj p (bin 4 (high d) (bin 3 (guardAt d) q)))
def exAt (d p q : M) := someAt (high (S d)) (conj p (someAt (high d) (conj (guardAt d) q)))
def wrap (d p : M) := someAt (high d) (conj (natural (high d)) p)

/-- A partial interpretation of set codes. graph p a z v means p
defines exactly the value v at output name z on the assignment a.
claim p a P expresses uniform agreement with P on names for a. -/
structure Reading (M : Type) where
  graph : M → M → M → M → Prop
  claim : M → M → Prop → Prop
  closed : M → Prop

def Fresh (d j z : M) : Prop := ∃ i, z = high i ∧ le d i ∧ lt i j

def Operation (R : Reading M) (g : B.ArithGraph.Ternary) (f : M → M → M) : Prop :=
  ∀ d j z a p q v w, Drops a d (num 0) → Fresh d j z →
    R.graph p a (high j) v → R.graph q a (high (S j)) w →
    R.graph (opAt g j z p q) a z (f v w)

/-- Local interpretation laws only involve set templates and values.
They do not mention arithmetic syntax, TB, Holds or Horn acceptance. -/
structure Laws (R : Reading M) : Prop where
  var : ∀ l i j z a v, Drops a (add l (S i)) (num 0) → Fresh (add l (S i)) j z →
    Gets a i v → R.graph (bin 0 (high l) z) a z v
  zero : ∀ d j z a, Drops a d (num 0) → Fresh d j z → R.graph (emptyAt z) a z (num 0)
  succ : ∀ d j z a p v, Drops a d (num 0) → Fresh d j z → R.graph p a (high j) v →
    R.graph (succAt j z p) a z (S v)
  plus : Operation R B.ArithGraph.addition add
  times : Operation R B.ArithGraph.multiplication mul
  power : Operation R B.ArithGraph.exponentiation pow
  eq : ∀ d a p q v w, Drops a d (num 0) →
    R.graph p a (high d) v → R.graph q a (high (S d)) w →
    R.claim (relationAt 0 d p q) a (v = w)
  mem : ∀ d a p q v w, Drops a d (num 0) →
    R.graph p a (high d) v → R.graph q a (high (S d)) w →
    R.claim (relationAt 1 d p q) a (lt v w)
  imp : ∀ p q a P Q, R.claim p a P → R.claim q a Q → R.claim (bin 3 p q) a (P → Q)
  both : ∀ p q a P Q, R.claim p a P → R.claim q a Q → R.claim (conj p q) a (P ∧ Q)
  bot : ∀ a, R.claim (botCode M) a False
  all : ∀ d p q a v (P : M → Prop), Drops a d (num 0) → R.graph p a (high (S d)) v →
    (∀ i, R.claim q (pair i a) (P i)) → R.claim (allAt d p q) a (∀ i, lt i v → P i)
  ex : ∀ d p q a v (P : M → Prop), Drops a d (num 0) → R.graph p a (high (S d)) v →
    (∀ i, R.claim q (pair i a) (P i)) → R.claim (exAt d p q) a (∃ i, lt i v ∧ P i)
  bind : ∀ d p a (P : M → Prop), Drops a d (num 0) →
    (∀ i, R.claim p (pair i a) (P i)) → R.claim (wrap d p) a (∃ i, P i)
  root : ∀ p P, R.claim p (num 0) P → (R.closed p ↔ P)

def Val (R : Reading M) (t d j z p : M) : Prop :=
  ∀ a, Drops a d (num 0) → Fresh d j z → ∃ v, Evaluates t a v ∧ R.graph p a z v

def Mat (R : Reading M) (c d p : M) : Prop :=
  ∀ a, Drops a d (num 0) → Cell c a (Holds c a) ∧ R.claim p a (Holds c a)

def Blk (R : Reading M) (k c d p : M) : Prop :=
  ∀ a, Drops a d (num 0) → R.claim p a (PrefixPA.Accept k c a)

def TrueBlock (r : M) := ∃ k c, r = pair k c ∧ PrefixPA.Accept k c (num 0)

def inv (R : Reading M) : PAInd.Inv M :=
  ⟨Val R, Mat R, Blk R, fun r p => (R.closed p ↔ TrueBlock r)⟩

end LTF.I.Translate.Internal
