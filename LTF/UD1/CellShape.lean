import LTF.UD1.Comparison
import LTF.UD1.CellNodes

/-! Decompose the two bounded tests and the full digit equation.
Only the three binary graph predicates of the translation are replaced
by their open, three-name consequences. All quantifiers guarding
temporary arithmetic values remain in their original nesting order. -/
namespace LTF.UD1.CellShape
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge)
open GraphForm (unitAt)

def node (i : Nat) (p q r : Formula) := ex i (ex (i+1) (conj p (conj q r)))
def radix (i z : Nat) := node i (eq 70 i) (unitAt (i+1)) (edge .plus i (i+1) z)
def offset (i z : Nat) := node i (eq 70 i) (eq 120 (i+1)) (edge .times i (i+1) z)
def indexAt (i z : Nat) :=
  node i (eq 121 i) (offset (i+2) (i+1)) (edge .plus i (i+1) z)
def scale (i z : Nat) :=
  node i (radix (i+2) i) (indexAt (i+2) (i+1)) (edge .power i (i+1) z)
def upperDigit := node 160 (eq 122 160) (radix 162 161) (mem 160 161)
def upperRemainder := node 162 (eq 161 162) (scale 164 163) (mem 162 163)
def innerProduct := node 170 (radix 172 170) (eq 160 171) (edge .times 170 171 169)
def innerSum := node 168 (eq 122 168) innerProduct (edge .plus 168 169 167)
def outerProduct := node 166 (scale 168 166) innerSum (edge .times 166 167 165)
def outerSum := node 164 (eq 161 164) outerProduct (edge .plus 164 165 163)
def identity := node 162 (eq 2 162) outerSum (eq 162 163)
def query := conj upperDigit (conj upperRemainder identity)

private def pure (p : Formula) : Rule p p := (Seq.self (Γ := []) p).proof
private def map {p q r a b c : Formula} (i : Nat)
    (x : Rule p a) (y : Rule q b) (z : Rule r c) :
    Rule (node i p q r) (node i a b c) := by
  let H := conj p (conj q r)
  have h : Seq [H] H := Seq.top
  have t := Seq.pair ((Seq.mp.liftTree x).mp h.first)
    (Seq.pair ((Seq.mp.liftTree y).mp h.second.first) ((Seq.mp.liftTree z).mp h.second.second))
  exact Stage.liftEx i (Stage.liftEx (i+1) t.intro.proof)

private def smallBase := map 162 (pure (eq 70 162)) (pure (unitAt 163)) CellNodes.smallBase
def digitBound : Rule (Comparison.smallDigit 122) upperDigit :=
  map 160 (pure (eq 122 160)) smallBase (pure (mem 160 161))

private def remainderBase :=
  map 166 (pure (eq 70 166)) (pure (unitAt 167)) CellNodes.remainderBase
private def remainderOffset :=
  map 168 (pure (eq 70 168)) (pure (eq 120 169)) CellNodes.remainderOffset
private def remainderIndex :=
  map 166 (pure (eq 121 166)) remainderOffset CellNodes.remainderIndex
private def remainderScale := map 164 remainderBase remainderIndex CellNodes.remainderScale

def remainderBound : Rule (Comparison.smallRemainder 122 160 161) upperRemainder :=
  map 162 (pure (eq 161 162)) remainderScale (pure (mem 162 163))

private def equationBase :=
  map 170 (pure (eq 70 170)) (pure (unitAt 171)) CellNodes.equationBase
private def equationOffset :=
  map 172 (pure (eq 70 172)) (pure (eq 120 173)) CellNodes.equationOffset
private def equationIndex :=
  map 170 (pure (eq 121 170)) equationOffset CellNodes.equationIndex
private def equationScale := map 168 equationBase equationIndex CellNodes.equationScale

private def baseNode :=
  map 172 (pure (eq 70 172)) (pure (unitAt 173)) CellNodes.innerBase
private def productNode := map 170 baseNode (pure (eq 160 171)) CellNodes.innerProduct
private def sumNode := map 168 (pure (eq 122 168)) productNode CellNodes.innerSum
private def scaled := map 166 equationScale sumNode CellNodes.outerProduct
private def combined := map 164 (pure (eq 161 164)) scaled CellNodes.outerSum

def equation : Rule (Comparison.equation 122 160 161) identity :=
  map 162 (pure (eq 2 162)) combined (pure (eq 162 163))

def derive : Rule (Comparison.facts 122 160 161) query := by
  let H := Comparison.facts 122 160 161
  have h : Seq [H] H := Seq.top
  have x := (Seq.mp.liftTree digitBound).mp h.first
  have t := h.second.second.second
  have y := (Seq.mp.liftTree remainderBound).mp t.first
  have z := (Seq.mp.liftTree equation).mp t.second
  exact (Seq.pair x (Seq.pair y z)).intro.proof

#print axioms digitBound
#print axioms remainderBound
#print axioms equation
#print axioms derive

end LTF.UD1.CellShape
