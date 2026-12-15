import LTF.TOP3.Separator
import LTF.TOP2.LanguageSeparation

/-!
The rank construction and the least moved ordinal use these eleven
instances of separation. Each instance has arbitrary parameters.
The raw quotient version will first translate the open matrix.
-/
namespace LTF.TOP3.Stage
open LTF.B.ArithGraph

def diagonal : Scoped 2 := existsF
  (conj (entry (u (1 : Fin 2)) (u (0 : Fin 2)) (fresh 2)) (mem (u (0 : Fin 2)) (fresh 2)))

def conflict : Scoped 3 :=
  let x := u (fresh 3)
  let y := fresh 4
  existsF (existsF (conj (entry (u₂ (1 : Fin 3)) (u₂ (0 : Fin 3)) x)
    (conj (entry (u₂ (2 : Fin 3)) (u₂ (0 : Fin 3)) y) (neg (eq x y)))))

def keep : Scoped 2 :=
  existsF (existsF (conj (mem (u (fresh 2)) (u₂ (1 : Fin 2)))
    (orderedPair (u₂ (0 : Fin 2)) (u (fresh 2)) (fresh 3))))

def collectTest : Scoped 3 :=
  let j := u (fresh 3)
  let Y := fresh 4
  existsF (existsF (conj (mem j (u₂ (1 : Fin 3)))
    (conj (mem Y (u₂ (2 : Fin 3))) (conj (B.EmbeddingFormula.rankStage j Y)
      (orderedPair (u₂ (0 : Fin 3)) j Y)))))

def nextTest : Scoped 3 :=
  let j := u (fresh 3)
  let Y := fresh 4
  existsF (existsF (conj (mem j (u₂ (2 : Fin 3)))
    (conj (entry (u₂ (1 : Fin 3)) j Y)
      (B.EmbeddingFormula.subset (u₂ (0 : Fin 3)) Y))))

def existsStage : Scoped 1 :=
  existsF (B.EmbeddingFormula.rankStage (u (0 : Fin 1)) (fresh 1))

inductive Query where
  | difference
  | onGraph
  | ordinal
  | moved
  | disagreement
  | restrict
  | previous
  | subsets
  | absent
  | numbers
  | contained

def Query.matrix : Query → B.Fm
  | .difference => .neg (.mem 0 1)
  | .onGraph => diagonal.body
  | .ordinal => (B.EmbeddingFormula.ordinal (m := 1) 0).body
  | .moved => (neg (entry (m := 2) 1 0 0)).body
  | .disagreement => conflict.body
  | .restrict => keep.body
  | .previous => collectTest.body
  | .subsets => nextTest.body
  | .absent => .neg existsStage.body
  | .numbers => (natural (m := 1) 0).body
  | .contained => (B.EmbeddingFormula.subset (m := 2) 0 1).body

variable {α : Type} {r : α → α → Prop}

def Cuts (r : α → α → Prop) :=
  ∀ q : Query, B.Valid r (B.ZAx.sep q.matrix).form

theorem Cuts.ofAll (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) : Cuts r :=
  fun q => sep q.matrix

end LTF.TOP3.Stage
