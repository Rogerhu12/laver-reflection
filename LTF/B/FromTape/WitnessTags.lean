import LTF.B.FromTape.WitnessHeights

/-! The syntax constructors use the fixed tags zero through four.
Only two starting depths occur in the language and satisfaction clauses.
The numeral builders differ by binder names and by the double negation
which the compact implementation omits. -/
namespace LTF.B.FromTape.Body.Witness
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)

structure Convert (p q : Formula) where
  toTarget : Arrow p q
  toSource : Arrow q p

namespace Convert
variable {p q r s : Formula}

def refl (p : Formula) : Convert p p := ⟨same p,same p⟩

def chain (a : Convert p q) (b : Convert q r) : Convert p r :=
  ⟨follow a.toTarget b.toTarget,follow b.toSource a.toSource⟩

def pair (a : Convert p q) (b : Convert r s) : Convert (conj p r) (conj q s) :=
  ⟨both a.toTarget b.toTarget,both a.toSource b.toSource⟩

def imply (a : Convert p q) (b : Convert r s) : Convert (imp p r) (imp q s) :=
  ⟨contraCov a.toSource b.toTarget,contraCov a.toTarget b.toSource⟩

def flip (a : Convert p q) : Convert (neg p) (neg q) :=
  ⟨negate a.toSource,negate a.toTarget⟩

def either (a : Convert p q) (b : Convert r s) :
    Convert (imp (neg p) r) (imp (neg q) s) := a.flip.imply b

def equiv (a : Convert p q) (b : Convert r s) : Convert (iff p r) (iff q s) :=
  (a.imply b).pair (b.imply a)

def forallAt (i : Nat) (a : Convert p q) : Convert (all i p) (all i q) :=
  ⟨under i a.toTarget,under i a.toSource⟩

def existsAt (i : Nat) (a : Convert p q) : Convert (ex i p) (ex i q) :=
  ⟨underEx i a.toTarget,underEx i a.toSource⟩

def all2 (i : Nat) (a : Convert p q) : Convert (all i (all (i+1) p)) (all i (all (i+1) q)) :=
  forallAt i (forallAt (i+1) a)

def all3 (i : Nat) (a : Convert p q) :
    Convert (all i (all (i+1) (all (i+2) p))) (all i (all (i+1) (all (i+2) q))) :=
  all2 i (forallAt (i+2) a)

end Convert

private def short : Nat → Nat → Nat → Formula
  | 0, x, n => all n (neg (mem n x))
  | k+1, x, n => neg (all n (imp (short k n (n+1)) (neg (successor n x (n+1)))))

def long : Nat → Nat → Nat → Formula
  | 0, x, n => all n (neg (mem n x))
  | k+1, x, n => ex n (conj (long k n (n+1)) (successor n x (n+1)))

private def expand (i : Nat) (p q : Formula) :
    Convert (neg (all i (imp p (neg q)))) (ex i (conj p q)) := by
  let u := imp p (neg q)
  have d : Seq [u] (neg (neg u)) := Seq.deny Seq.top.weak Seq.top
  exact ⟨compact i p q,negate (under i d.intro.proof)⟩

private def expandAt : (k x n : Nat) → Convert (short k x n) (long k x n)
  | 0, x, n => .refl (all n (neg (mem n x)))
  | k+1, x, n =>
    let a := expand n (short k n (n+1)) (successor n x (n+1))
    a.chain (.existsAt n ((expandAt k n (n+1)).pair (.refl _)))

private def tagChange (k n : Nat)
    (f : Index.indices id (fromB (B.nm k n)) = Index.indices id (short k n (n+1))) :
    Convert (fromB (B.nm k n)) (long k n (n+1)) :=
  Convert.chain ⟨Index.sound f,Index.sound f.symm⟩ (expandAt k n (n+1))

private def tag10_0 : Convert (fromB (B.nm 0 14)) (long 0 14 15) :=
  tagChange 0 14 rfl

private def tag10_1 : Convert (fromB (B.nm 1 14)) (long 1 14 15) :=
  tagChange 1 14 rfl

private def tag10_2 : Convert (fromB (B.nm 2 12)) (long 2 12 13) :=
  tagChange 2 12 rfl

private def tag10_3 : Convert (fromB (B.nm 3 14)) (long 3 14 15) :=
  tagChange 3 14 rfl

private def tag10_4 : Convert (fromB (B.nm 4 14)) (long 4 14 15) :=
  tagChange 4 14 rfl

private def tag11_0 : Convert (fromB (B.nm 0 15)) (long 0 15 16) :=
  tagChange 0 15 rfl

private def tag11_1 : Convert (fromB (B.nm 1 15)) (long 1 15 16) :=
  tagChange 1 15 rfl

private def tag11_2 : Convert (fromB (B.nm 2 13)) (long 2 13 14) :=
  tagChange 2 13 rfl

private def tag11_3 : Convert (fromB (B.nm 3 15)) (long 3 15 16) :=
  tagChange 3 15 rfl

private def tag11_4 : Convert (fromB (B.nm 4 15)) (long 4 15 16) :=
  tagChange 4 15 rfl

structure Tags (n : Nat) where
  equality : Convert (fromB (B.nm 0 (n+4))) (long 0 (n+4) (n+5))
  membership : Convert (fromB (B.nm 1 (n+4))) (long 1 (n+4) (n+5))
  negative : Convert (fromB (B.nm 2 (n+2))) (long 2 (n+2) (n+3))
  implication : Convert (fromB (B.nm 3 (n+4))) (long 3 (n+4) (n+5))
  universal : Convert (fromB (B.nm 4 (n+4))) (long 4 (n+4) (n+5))

def tags10 : Tags 10 := ⟨tag10_0,tag10_1,tag10_2,tag10_3,tag10_4⟩
def tags11 : Tags 11 := ⟨tag11_0,tag11_1,tag11_2,tag11_3,tag11_4⟩

#print axioms tags10
#print axioms tags11

end LTF.B.FromTape.Body.Witness
