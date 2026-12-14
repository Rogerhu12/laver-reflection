import LTF.EXPORT.SchemeBodyTags

/-! The generators at depth 10 are used positively. The generators
at depth 11 occur under the leastness implication and in the guards
of the truth clauses. Each guard conversion is bidirectional. -/
namespace LTF.EXPORT.SchemeBody.Language
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

def digit (independent : Bool) (k n : Nat) :=
  if independent then long k n (n+1) else fromB (B.nm k n)

abbrev Digit (k n : Nat) := Convert (digit false k n) (digit true k n)

def unary (b : Bool) (k n p a : Nat) :=
  ex n (conj (digit b k n) (ordered (n+1) p n a))

def binary (b : Bool) (k n p x y : Nat) :=
  ex n (conj (ordered (n+1) n x y) (unary b k (n+1) p n))

def unaryStep (k n p a : Nat) (d : Digit k n) :
    Convert (unary false k n p a) (unary true k n p a) :=
  .existsAt n (d.pair (.refl _))

def binaryStep (k n p x y : Nat) (d : Digit k (n+1)) :
    Convert (binary false k n p x y) (binary true k n p x y) :=
  .existsAt n ((Convert.refl _).pair (unaryStep k (n+1) p n d))

def tri (n : Nat) (p : Formula) := all n (all (n+1) (all (n+2) p))
def duo (n : Nat) (p : Formula) := all n (all (n+1) p)

def tripleGuard (n x y : Nat) (p : Formula) :=
  conj (mem n x) (conj (mem (n+1) y) p)

def singleRule (b : Bool) (n l : Nat) (p : Formula) :=
  duo n (imp (conj (mem n l) (unary b 2 (n+2) (n+1) n)) p)

def doubleRule (b : Bool) (k n x y : Nat) (p : Formula) :=
  tri n (imp (tripleGuard n x y (binary b k (n+3) (n+2) n (n+1))) p)

variable {p q : Formula}

private def guardStep (n x y : Nat) (c : Convert p q) :
    Convert (tripleGuard n x y p) (tripleGuard n x y q) :=
  (Convert.refl _).pair ((Convert.refl _).pair c)

def singleStep (n l : Nat) (d : Digit 2 (n+2)) (c : Convert p q) :
    Convert (singleRule false n l p) (singleRule true n l q) :=
  .all2 n (((Convert.refl _).pair (unaryStep 2 (n+2) (n+1) n d)).imply c)

def doubleStep (k n x y : Nat) (d : Digit k (n+4)) (c : Convert p q) :
    Convert (doubleRule false k n x y p) (doubleRule true k n x y q) :=
  .all3 n ((guardStep n x y (binaryStep k (n+3) (n+2) n (n+1) d)).imply c)

def atoms (b : Bool) (n : Nat) :=
  imp (neg (binary b 0 (n+3) (n+2) n (n+1))) (binary b 1 (n+3) (n+2) n (n+1))

def atomic (b : Bool) (n i l : Nat) :=
  tri n (imp (tripleGuard n i i (atoms b n)) (mem (n+2) l))

def generated (b : Bool) (n i l : Nat) :=
  conj (atomic b n i l)
    (conj (singleRule b n l (mem (n+1) l))
      (conj (doubleRule b 3 n l l (mem (n+2) l)) (doubleRule b 4 n i l (mem (n+2) l))))

def atomsStep (n : Nat) (d : Tags n) : Convert (atoms false n) (atoms true n) :=
  (binaryStep 0 (n+3) (n+2) n (n+1) d.equality).either
    (binaryStep 1 (n+3) (n+2) n (n+1) d.membership)

def generators (n i l : Nat) (d : Tags n) :
    Convert (generated false n i l) (generated true n i l) :=
  let a : Convert (atomic false n i l) (atomic true n i l) :=
    .all3 n ((guardStep n i i (atomsStep n d)).imply (.refl (mem (n+2) l)))
  a.pair ((singleStep n l d.negative (.refl (mem (n+1) l))).pair
    ((doubleStep 3 n l l d.implication (.refl (mem (n+2) l))).pair
      (doubleStep 4 n i l d.universal (.refl (mem (n+2) l)))))

def least (b : Bool) :=
  conj (generated b 10 6 7)
    (all 10 (imp (generated b 11 6 10) (all 11 (imp (mem 11 7) (mem 11 10)))))

def leastStep : Arrow (least false) (least true) :=
  both (generators 10 6 7 tags10).toTarget
    (under 10 (contraCov (generators 11 6 10 tags11).toSource (same _)))

private def expression : Reify.Exact (LaverReflection.language (N 6) (N 7)) :=
  Reify.syntaxKit.lang (n := N 6) (l := N 7) () ()

def target := fromB (expression (N 10)).val

def original := fromB (B.EmbeddingFormula.language (6 : Fin 10) 7).body

private theorem originalShape : original = least false := rfl
private theorem targetShape : target = least true := rfl

def comparison : Arrow original target := by
  rw [originalShape,targetShape]
  exact leastStep


def leastBack : Arrow (least true) (least false) :=
  both (generators 10 6 7 tags10).toSource
    (under 10 (contraCov (generators 11 6 10 tags11).toTarget (same _)))

def comparisonBack : Arrow target original := by
  rw [originalShape,targetShape]
  exact leastBack

#print axioms comparisonBack
#print axioms comparison

end LTF.EXPORT.SchemeBody.Language
