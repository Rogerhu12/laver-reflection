import LTF.U1.Geometry

/-! G14. Local certificates as in UG3/Certificate, UG3/TruthOn,
UG3/RestrictEscape, UG3/Target and UG3/RankHeight. Keeping the names of
the five parameters makes reflection and the two image tests agree on
the *same* small graph. The codomain of the lift is renamed from 107
to 290 before relativizing, since 107 is bound in the truth clauses. -/
namespace LTF.UG2.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (F D K V small i j)
open Descent (edge)
open OpenB (read)

def le (a b : Nat) := imp (neg (mem a b)) (eq a b)
def motion (g : Nat) := ex 101 (conj (mem 101 100) (neg (edge g 101 101)))
def exitAt (g : Nat) := conj (mem 102 100) (conj (edge g 102 103) (neg (mem 103 100)))
def out (g : Nat) := ex 102 (ex 103 (exitAt g))
def rank (i v : Fin 140) := OpenB.read (B.EmbeddingFormula.rankStage i v)
def level (i v : Fin 140) := conj (OpenB.read (B.EmbeddingFormula.limit i)) (rank i v)

def ordinal (x : Nat) := conj (Endpoint.trans x)
  (all 64 (imp (mem 64 x) (Endpoint.trans 64)))

def agreesAt (v g h : Nat) := all 104 (imp (mem 104 v)
  (all 105 (iff (edge g 104 105) (edge h 104 105))))

def arity := read (B.ArithGraph.natural (100 : Fin 101))
def syntaxAt := read (B.EmbeddingFormula.language (100 : Fin 104) 101)
def tableAt (v : Fin 104) := read (B.EmbeddingFormula.tarski (100 : Fin 104) v 101 102)
def truthOn (v : Fin 104) := all 100 (imp arity
  (ex 101 (ex 102 (conj syntaxAt (tableAt v)))))

def covers (d b g : Nat) := all 27 (imp (mem 27 d)
  (ex 2 (conj (edge g 27 2) (mem 2 b))))
def cuts (d g : Nat) := all 100 (imp (le 100 d)
  (imp (motion g) (out g)))
def candidate (v : Fin 120) (g : Nat) := ex 73 (ex 74 (conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (conj (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 73))
      (conj (OpenB.read (B.EmbeddingFormula.elementary (74 : Fin 120) v 73))
        (agreesAt v.val g 74)))))
def testOn (v : Fin 120) (g : Nat) := all 106 (imp (edge g 27 106)
  (conj (all 109 (imp (edge g 27 109) (eq 109 106))) (candidate v g)))
def localTest (g : Nat) := testOn 68 g
def comparisons (d g : Nat) := all 27 (all 68 (imp (mem 27 d)
  (imp (level 27 68) (imp (truthOn 68) (localTest g)))))

def certificate (d v : Fin 140) (b g a : Nat) := conj (level d v)
  (conj (ordinal b)
  (conj (covers d.val b g)
  (conj (cuts d.val g)
  (conj (comparisons d.val g) (Height.describes v.val a g)))))

def low := certificate 116 117 small 119 118
def high := certificate 35 40 j K Height.B
def body (r : Nat) := conj (mem small r) (conj (mem 119 r) low)
def existsIn (r : Nat) := ex small (ex 119 (body r))
def images := conj (edge F small j) (conj (edge F 119 K) (edge F 117 V))

def hasSmall := ex small (ex 119 low)
def inputs := conj (mem 116 D) (conj (mem 117 D) (mem 118 D))
def locations := conj (mem 116 D) (conj (mem 117 D)
  (conj (mem small D) (conj (mem 119 D) (mem 118 D))))
def observations := conj (edge F 116 i) (conj (edge F 118 Height.B) images)
def actual := conj ((valid 108 1).change 107 290) (agrees F 108)

end LTF.UG2.Small
