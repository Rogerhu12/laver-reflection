import LTF.U1.Boundary

/-! Take the source truth relation at every internal arity. The
    predicate is independent of a target and of a chosen embedding. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open OpenB (read)
set_option maxRecDepth 8192

def arity := read (B.ArithGraph.natural (100 : Fin 101))
def syntaxAt := read (B.EmbeddingFormula.language (100 : Fin 104) 101)
def tableAt (v : Fin 104) := read (B.EmbeddingFormula.tarski (100 : Fin 104) v 101 102)
def truthOn (v : Fin 104) := all 100 (imp arity
  (ex 101 (ex 102 (conj syntaxAt (tableAt v)))))

private def data := conj syntaxAt (conj (tableAt 30)
  (conj (read (B.EmbeddingFormula.tarski (100 : Fin 104) 91 101 103))
    (read (B.EmbeddingFormula.agreement (92 : Fin 104) 100 30 91 101 102 103))))

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp h r hr

def sourceTruth : Rule inclusion (truthOn 30) := by
  have h : Seq [arity,inclusion] inclusion := Seq.top.weak
  have t : Seq [arity,inclusion] (Height.block [101,102,103] data) := h.second.spec.mp Seq.top
  let w := ex 101 (ex 102 (conj syntaxAt (tableAt 30)))
  have a : Seq [data,arity,inclusion] data := Seq.top
  have y : Seq [data,arity,inclusion] w :=
    Seq.witness 101 (Seq.witness 102 (Seq.pair a.first a.second.first))
  have z := (Height.unpack [101,102,103] y (by decide +kernel)).intro.mp t
  exact (Seq.gen 100 z.intro (fresh (by decide +kernel))).intro.proof

end LTF.UG3.Small
