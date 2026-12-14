import LTF.U1.Boundary

/-! Direct truth agreement for the same assignment in the two ranks. -/
namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open OpenB (read)
open EntryCanon (query)

def natTest := Statement.inductiveAtZero.change 0 102
def lang := read (B.EmbeddingFormula.language (102 : Fin 106) 103)
def truth (v t : Nat) := read (B.EmbeddingFormula.tarski (102 : Fin 106)
  (Fin.ofNat 106 v) 103 (Fin.ofNat 106 t))
def tuples (v : Nat) :=
  read (B.EmbeddingFormula.mapsTo (106 : Fin 107) 102 (Fin.ofNat 107 v))
def agree (v : Nat) := all 106 (imp (tuples v) (all 107 (imp (mem 107 103)
  (iff (read (B.ArithGraph.entry (104 : Fin 108) 107 106))
    (read (B.ArithGraph.entry (105 : Fin 108) 107 106))))))
def evidence (v w : Nat) :=
  conj lang (conj (truth v 104) (conj (truth w 105) (agree v)))
def raw (v w : Nat) := all 102 (imp natTest (ex 103 (ex 104 (ex 105 (evidence v w)))))
def pointwise (v : Nat) := all 64 (imp (mem 64 v) (query 86 64 64))
def rawBase := all 61 (all 63 (imp
  (conj (mem 61 84) (conj (query 86 61 63) (pointwise 61))) (raw 61 63)))
def rawStep := all 60 (all 61 (all 62 (all 63
  (imp (conj (query 86 60 62) (conj (query 86 61 63) (raw 60 61))) (raw 62 63)))))

end LTF.UG1.Include
