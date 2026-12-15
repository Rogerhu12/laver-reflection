import LTF.UG3.Padded

/-! Put the G06 argument in the names of the right-hand column. First
    move the internal arities above all six external parameters.
    Then substitute in an order that frees the old name 30 first. -/
namespace LTF.UG3.G06
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open OpenB (read)
open EntryCanon (query)
set_option maxRecDepth 16384

def originalAt (j d v : Fin 120) := read (B.EmbeddingFormula.elementary j d v)
def resultAt (k x y : Fin 124) := all 120 (imp (read (B.ArithGraph.natural (120 : Fin 121)))
  (ex 121 (ex 122 (ex 123 (conj (read (B.EmbeddingFormula.language (120 : Fin 124) 121))
    (conj (read (B.EmbeddingFormula.tarski (120 : Fin 124) x 121 122))
      (conj (read (B.EmbeddingFormula.tarski (120 : Fin 124) y 121 123))
        (read (B.EmbeddingFormula.agreement k 120 x y 121 122 123)))))))))

def premises (j d v k x y : Nat) := conj (conj (mem x d) (all 37 (imp (mem 37 x) (mem 37 d))))
  (conj (all 37 (imp (mem 37 y) (mem 37 v))) (conj (query j x y)
    (conj (conj (graph k x) (agreesOn k j x)) (Tuple.maps k x y))))
private def source : Rule (originalAt 86 84 85) original :=
  Alpha.sound 128 _ _ (by decide +kernel)
private def target : Rule conclusion (resultAt 53 30 91) :=
  Alpha.sound 128 _ _ (by decide +kernel)

def law (j d v : Fin 120) (k x y : Fin 124) :=
  imp (originalAt j d v) (imp (premises j.val d.val v.val k.val x.val y.val) (resultAt k x y))

private def generic (u : Inputs) : Tree (law 86 84 85 53 30 91) :=
  cut source (cut (restriction u) (underImp bounds target))

private def smaller (u : Inputs) : Tree (law 86 84 85 53 68 91) := by
  have h : Seq [] (law 86 84 85 53 68 91) :=
    (Seq.mp.liftTree (.generalize 30 (generic u))).inst 68 (by decide +kernel)
  exact h.proof

private def larger (u : Inputs) : Tree (law 86 84 85 53 68 73) := by
  have h : Seq [] (law 86 84 85 53 68 73) :=
    (Seq.mp.liftTree (.generalize 91 (smaller u))).inst 73 (by decide +kernel)
  exact h.proof

private def trimmed (u : Inputs) : Tree (law 86 84 85 74 68 73) := by
  have h : Seq [] (law 86 84 85 74 68 73) :=
    (Seq.mp.liftTree (.generalize 53 (larger u))).inst 74 (by decide +kernel)
  exact h.proof

private def domain (u : Inputs) : Tree (law 86 30 85 74 68 73) := by
  have h : Seq [] (law 86 30 85 74 68 73) :=
    (Seq.mp.liftTree (.generalize 84 (trimmed u))).inst 30 (by decide +kernel)
  exact h.proof

private def codomain (u : Inputs) : Tree (law 86 30 107 74 68 73) := by
  have h : Seq [] (law 86 30 107 74 68 73) :=
    (Seq.mp.liftTree (.generalize 85 (domain u))).inst 107 (by decide +kernel)
  exact h.proof

def column (u : Inputs) : Tree (law 108 30 107 74 68 73) := by
  have h : Seq [] (law 108 30 107 74 68 73) :=
    (Seq.mp.liftTree (.generalize 86 (codomain u))).inst 108 (by decide +kernel)
  exact h.proof

end LTF.UG3.G06
