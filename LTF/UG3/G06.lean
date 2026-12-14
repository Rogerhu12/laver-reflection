import LTF.UG3.Need

/-! Exact sequents of the independent UG1 relativization calculation
    (integration/UG1 at 89c5ff2d). The syntax here keeps that branch's
    original names so no renaming of the supplied derivations is
    required. Only the inputs are shared. This consumer has different
    source, image and restriction graphs from the critical sequence. -/
namespace LTF.UG3.G06
open LTF.C LTF.C.Hilbert LTF.U1 LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Coordinate (total)
set_option maxRecDepth 16384

def graph (f d : Nat) := conj
  (all 36 (imp (mem 36 f) (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38))))))
  (Coordinate.total f d)
def agreesOn (f g d : Nat) := all 37 (imp (mem 37 d)
  (all 38 (iff (query f 37 38) (query g 37 38))))
def image := query 86 30 91
def original := read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)
def localMap := conj (graph 53 30) (agreesOn 53 86 30)
def inside := conj (mem 30 84) (all 37 (imp (mem 37 30) (mem 37 84)))

def padded (s t d v : Nat) := conj (Tuple.maps t 70 v)
  (conj (query t 100 d) (agreesOn s t 100))

def entry (f s t i x y : Nat) := conj (query s i x) (conj (query t i y) (query f x y))
def move (f s t i : Nat) := ex 45 (ex 46 (entry f s t i 45 46))
def transports (f n s t : Nat) := all 36 (imp (mem 36 n) (move f s t 36))
def inputTuple := Tuple.maps 104 100 30
def control := conj (succAt 100 70) (conj inside (conj image
  (conj (total 86 84) (conj localMap (Tuple.maps 53 30 91)))))

def evaluates (s t d v r u : Nat) := all s (all t
  (imp (conj (Tuple.maps s 100 d) (padded s t d v))
    (iff (query r 106 s) (query u 107 t))))
def codeReads := conj (mem 107 71)
  (conj (evaluates 104 74 30 84 102 72) (evaluates 105 75 91 85 103 73))
def relative := all 106 (imp (mem 106 101) (ex 107 codeReads))
def same (i f r s u t : Nat) := all i (imp (mem i f) (iff (query r i s) (query u i t)))
def ambientSame := same 107 71 72 74 73 75
def localSame := same 106 101 102 104 103 105
def ambientResult := conj (Tuple.maps 75 70 85)
  (conj (transports 86 70 74 75) ambientSame)
def ambientAgreement := all 74 (imp (Tuple.maps 74 70 84) (ex 75 ambientResult))
def localResult := conj (Tuple.maps 105 100 91)
  (conj (transports 53 100 104 105) localSame)
def localAgreement := all 104 (imp inputTuple (ex 105 localResult))
def data := conj control (conj relative ambientAgreement)

def natural := read (B.ArithGraph.natural (100 : Fin 101))
def language := read (B.EmbeddingFormula.language (100 : Fin 104) 101)
def left := read (B.EmbeddingFormula.tarski (100 : Fin 104) 30 101 102)
def right := read (B.EmbeddingFormula.tarski (100 : Fin 104) 91 101 103)
def small := conj language (conj left right)
def bigLanguage := read (B.EmbeddingFormula.language (70 : Fin 104) 71)
def bigLeft := read (B.EmbeddingFormula.tarski (70 : Fin 104) 84 71 72)
def bigRight := read (B.EmbeddingFormula.tarski (70 : Fin 104) 85 71 73)
def large := conj bigLanguage (conj bigLeft bigRight)
def comparisonData := conj (conj inside (all 37 (imp (mem 37 91) (mem 37 85))))
  (conj natural (conj (succAt 100 70) (conj small large)))
def raw := read (B.EmbeddingFormula.agreement (53 : Fin 104) 100 30 91 101 102 103)
def result := conj language (conj left (conj right raw))
def answer := ex 101 (ex 102 (ex 103 result))
def ambient := conj bigLanguage (conj bigLeft (conj bigRight ambientAgreement))

/-- The four sequents from UG1.Rel, with the first evaluated at
    UG1.Rel.satisfaction. None mentions the UG3 pool or a column. -/
structure Inputs where
  realize : Rule original (imp natural (Height.block [101,102,103] small))
  supply : Rule original (imp natural (imp (succAt 100 70)
    (Height.block [71,72,73] ambient)))
  relativize : Rule comparisonData relative
  compareTuples : Rule data localAgreement

end LTF.UG3.G06
