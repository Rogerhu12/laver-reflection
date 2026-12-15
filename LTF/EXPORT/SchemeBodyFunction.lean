import LTF.EXPORT.SchemeBodyOrder
import LTF.EXPORT.SchemeBodyScope

/-! Compare the two function tests in both polarities. The first
conjunct moves the range witness under the test of membership in D.
That witness is fresh for the membership test. The second conjunct and
the additional range test are unchanged at these names. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

variable {p q r s : Formula}

def pairGraph (n d x y : Nat) :=
  all n (iff (mem n d) (imp (neg (eq n x)) (eq n y)))

def ordered (n d x y : Nat) :=
  ex n (ex (n+1) (conj (pairGraph (n+2) n x x)
    (conj (pairGraph (n+2) (n+1) x y) (pairGraph (n+2) d n (n+1)))))

def entry (n f i a : Nat) := ex n (conj (mem n f) (ordered (n+1) n i a))

private def singleValued (n f d : Nat) :=
  all n (imp (mem n d) (ex (n+1) (conj (entry (n+2) f n (n+1))
    (all (n+2) (imp (entry (n+3) f n (n+2)) (eq (n+1) (n+2)))))))

private def rightRange (n f r : Nat) :=
  all n (all (n+1) (imp (entry (n+2) f n (n+1)) (mem (n+1) r)))

private def oldGraph (n f d : Nat) :=
  all n (imp (mem n f)
    (ex (n+1) (ex (n+2) (conj (mem (n+1) d) (ordered (n+3) n (n+1) (n+2))))))

private def newGraph (n f d : Nat) :=
  all n (imp (mem n f)
    (ex (n+1) (conj (mem (n+1) d) (ex (n+2) (ordered (n+3) n (n+1) (n+2))))))

def oldFunction (n f d : Nat) := conj (oldGraph n f d) (singleValued n f d)
def newFunction (n f d : Nat) := conj (newGraph n f d) (singleValued n f d)

private theorem guardFree (n d : Nat) (small : d < n) : (mem (n+1) d).occurs (n+2) = false := by
  simp [occurs,show n+2 ≠ n+1 by omega,show n+2 ≠ d by omega]

def functionTo (n f d : Nat) (small : d < n) : Arrow (oldFunction n f d) (newFunction n f d) :=
  both (under n (contraCov (same (mem n f)) (underEx (n+1)
    (moveOut (n+2) (mem (n+1) d) (ordered (n+3) n (n+1) (n+2)) (guardFree n d small)))))
    (same (singleValued n f d))

def functionFrom (n f d : Nat) (small : d < n) : Arrow (newFunction n f d) (oldFunction n f d) :=
  both (under n (contraCov (same (mem n f)) (underEx (n+1)
    (moveIn (n+2) (mem (n+1) d) (ordered (n+3) n (n+1) (n+2)) (guardFree n d small)))))
    (same (singleValued n f d))

private def functionFormula (f d : Nat) : Reify.Exact (LaverReflection.functionOn (N f) (N d)) :=
  Reify.syntaxKit.func (f := N f) (d := N d) () ()

private def mapFormula (f d r : Nat) : Reify.Exact (LaverReflection.maps (N f) (N d) (N r)) :=
  Reify.syntaxKit.map (f := N f) (d := N d) (r := N r) () () ()

def functionAt (n f d : Nat) := (functionFormula f d (N n)).val
def mapAt (n f d r : Nat) := (mapFormula f d r (N n)).val

theorem functionCode (n f d : Nat) :
    (functionAt n f d).code = SchemeCode.read (LaverReflection.functionOn (N f) (N d) (N n) 0) :=
  (functionFormula f d (N n)).property

theorem mapCode (n f d r : Nat) :
    (mapAt n f d r).code = SchemeCode.read (LaverReflection.maps (N f) (N d) (N r) (N n) 0) :=
  (mapFormula f d r (N n)).property

variable {n : Nat}

theorem implementationFunction (f d : Fin n) :
    fromB (B.EmbeddingFormula.functionOn f d).body = oldFunction n f.val d.val := rfl

theorem independentFunction (m f d : Nat) :
    fromB (functionAt m f d) = newFunction m f d := rfl

private theorem implementationMap (f d r : Fin n) :
    fromB (B.EmbeddingFormula.mapsTo f d r).body =
      conj (oldFunction n f.val d.val) (rightRange n f.val r.val) := rfl

private theorem independentMap (m f d r : Nat) :
    fromB (mapAt m f d r) = conj (newFunction m f d) (rightRange m f r) := rfl

def function (f d : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.functionOn f d).body) (fromB (functionAt n f d)) := by
  rw [implementationFunction,independentFunction]
  exact functionTo _ _ _ d.isLt

def functionBack (f d : Fin n) :
    Arrow (fromB (functionAt n f d)) (fromB (B.EmbeddingFormula.functionOn f d).body) := by
  rw [implementationFunction,independentFunction]
  exact functionFrom _ _ _ d.isLt

def map (f d r : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.mapsTo f d r).body) (fromB (mapAt n f d r)) := by
  rw [implementationMap,independentMap]
  exact both (functionTo _ _ _ d.isLt) (same _)

def mapBack (f d r : Fin n) :
    Arrow (fromB (mapAt n f d r)) (fromB (B.EmbeddingFormula.mapsTo f d r).body) := by
  rw [implementationMap,independentMap]
  exact both (functionFrom _ _ _ d.isLt) (same _)

def sequence : Arrow OpenB.sequenceMap (fromB (mapAt 8 7 6 1)) :=
  map (7 : Fin 8) 6 1

theorem mapFresh (n f d r v : Nat) (hf : v ≠ f) (hd : v ≠ d) (hr : v ≠ r) :
    (fromB (mapAt n f d r)).occurs v = false := by
  have safe : Scope.Safe v (LaverReflection.maps (N f) (N d) (N r)) :=
    (Scope.kit v).map (f := N f) (d := N d) (r := N r) hf hd hr
  exact Scope.readClear safe (mapFormula f d r) (N n)

#check mapCode
#print axioms function
#print axioms functionBack
#print axioms map
#print axioms mapBack
#print axioms sequence

end LTF.EXPORT.SchemeBody
