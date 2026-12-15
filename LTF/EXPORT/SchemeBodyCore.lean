import LTF.EXPORT.SchemeCodes
import LTF.C.Quantified
import LTF.Integration.FixedTape

namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

/-! Pure Hilbert constructors reused from B4's witnessed comparison.
All conclusions below are actual object-language implication trees. -/
abbrev Arrow (p q : Formula) := Tree (imp p q)

variable {p q r s : Formula}

def both (d : Arrow p q) (e : Arrow r s) : Arrow (conj p r) (conj q s) := by
  have a : Seq [conj p r] (conj p r) := Seq.top
  exact (((Seq.mp.liftTree d).mp a.first).pair ((Seq.mp.liftTree e).mp a.second)).intro.proof

def same (p : Formula) : Arrow p p := (Seq.self (Γ := []) p).proof

def negate (d : Arrow p q) : Arrow (neg q) (neg p) := by
  have h : Seq [p,neg q] q := (Seq.mp.liftTree d).mp Seq.top
  exact (Seq.deny h Seq.top.weak).intro.proof

def under (i : Nat) (d : Arrow p q) : Arrow (all i p) (all i q) := by
  have h : Seq [all i p] (all i p) := Seq.top
  have k := (Seq.mp.liftTree d).mp h.spec
  exact (Seq.gen i k (by simp [Fresh,occurs])).intro.proof

def underEx (i : Nat) (d : Arrow p q) : Arrow (ex i p) (ex i q) :=
  negate (under i (negate d))

def pull (i : Nat) (d : Arrow (conj p q) r) (fr : p.occurs i = false) :
    Arrow (ex i (conj p q)) (conj p (ex i r)) := by
  have h : Seq [conj p q,ex i (conj p q)] (conj p q) := Seq.top
  have m := h.first.pair (Seq.witness i ((Seq.mp.liftTree d).mp h))
  exact (Seq.obtainEx Seq.top m (by simp [Fresh,ex,occurs])
    (by simp [conj,ex,occurs,fr])).intro.proof

def moveOut (i : Nat) (p q : Formula) (fr : p.occurs i = false) :
    Arrow (ex i (conj p q)) (conj p (ex i q)) :=
  pull i (show Arrow (conj p q) q from
    (Seq.second (q := q) (p := p) (Γ := [conj p q]) Seq.top).intro.proof) fr

def moveIn (i : Nat) (p q : Formula) (fr : p.occurs i = false) :
    Arrow (conj p (ex i q)) (ex i (conj p q)) := by
  have h : Seq [conj p (ex i q)] (conj p (ex i q)) := Seq.top
  have k : Seq [q,conj p (ex i q)] (conj p q) := h.first.weak.pair Seq.top
  exact (Seq.obtainEx h.second (Seq.witness i k) (by simp [Fresh,conj,ex,occurs,fr])
    (by simp [ex,occurs])).intro.proof

def compact (i : Nat) (p q : Formula) :
    Arrow (neg (all i (imp p (neg q)))) (ex i (conj p q)) := by
  have d : Seq [neg (neg (imp p (neg q)))] (imp p (neg q)) := Seq.dne Seq.top
  exact negate (under i d.intro.proof)


def follow {p q r : Formula} (a : Arrow p q) (b : Arrow q r) : Arrow p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

def contraCov (a : Arrow q p) (b : Arrow r s) : Arrow (imp p r) (imp q s) := by
  have u : Seq [q,imp p r] p := (Seq.mp.liftTree a).mp Seq.top
  have w : Seq [q,imp p r] (imp p r) := Seq.top.weak
  exact ((Seq.mp.liftTree b).mp (w.mp u)).intro.intro.proof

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


private def rightMatrix : Fm → Fm
  | .neg (.imp _ (.neg b)) => b
  | p => p

def implementationWitnesses := rightMatrix B.embedding.body
def implementationNatural := (B.ArithGraph.natural (m := 1) 0).body

theorem implementationSplit :
    B.embedding.body = .neg (.imp implementationNatural (.neg implementationWitnesses)) := rfl

end LTF.EXPORT.SchemeBody

namespace LTF.EXPORT.SchemeCode.Reify
open LaverReflection
def tailFormula : Exact (tailZ (N 0)) := syntaxKit.tail (m := N 0) ()
def matrix : LTF.B.Fm := (tailFormula (N 1)).val

theorem matrixCode : matrix.code = SchemeCode.read (tailZ (N 0) (N 1) 0) :=
  (tailFormula (N 1)).property
end LTF.EXPORT.SchemeCode.Reify
