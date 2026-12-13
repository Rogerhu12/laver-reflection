import LTF.UD1.BlockUnique

/-! Two successive divisions recover the digit. The two outer
decompositions have the same numeral as dividend and the same power
as radix. Their quotients, in slots 126 and 127, become the two
dividends for the inner decompositions with the common base d+1. -/
namespace LTF.UD1.Nested
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic

private theorem unchanged (p : Formula) (i j : Nat)
    (h : p.occurs i = false) : p.change i j = p := by
  induction p with
  | eq a b | mem a b =>
    simp [occurs] at h
    simp [change, Ne.symm h.1, Ne.symm h.2]
  | neg a ih => simp [change, ih h]
  | imp a b ih jh =>
    simp [occurs] at h
    simp [change, ih h.1, jh h.2]
  | all a b ih =>
    by_cases e : i = a
    · simp [change,e]
    have v : b.occurs i = false := by simpa [occurs,e] using h
    simp [change, Ne.symm e, ih v]

private def close {p q r : Formula} (i : Nat) (f : q.occurs i = false)
    (g : r.occurs i = false) (d : Rule (conj p q) r) :
    Rule (conj (ex i p) q) r := by
  let H := conj (ex i p) q
  have h : Seq [H] H := Seq.top
  have v : Seq [H] r := by
    apply Seq.obtainEx h.first _ (by simp [Fresh,H,conj,ex,occurs,f]) g
    exact (Seq.mp.liftTree d).mp (Seq.pair Seq.top h.second.weak)
  exact v.intro.proof

def outerAt := conj (eq 130 126) (conj (eq 133 127)
  (conj (BlockView.first 130 131 132) (BlockView.first 133 134 132)))
def outer := ex 140 (ex 130 (ex 131 (ex 132 (ex 133 (ex 134 outerAt)))))

def innerAt := conj (eq 131 122) (conj (eq 134 123)
  (conj (BlockView.first 130 131 126) (BlockView.first 133 134 127)))
def inner := ex 140 (ex 130 (ex 131 (ex 133 (ex 134 innerAt))))

private def outerRead : Rule (conj outerAt addLaw) (eq 126 127) := by
  let H := conj outerAt addLaw
  have h : Seq [H] H := Seq.top
  have d := (Seq.mp.liftTree BlockUnique.derive).mp (Seq.pair h.second h.first.second.second)
  have e : Seq [H] (eq 126 133) := eqMove h.first.first d.first rfl
  have t : Seq [H] (eq 126 127) := eqMove h.first.second.first e rfl
  exact t.intro.proof

def agree : Rule (conj outer addLaw) (eq 126 127) := by
  apply close 140 (by decide) (by decide)
  apply close 130 (by decide) (by decide)
  apply close 131 (by decide) (by decide)
  apply close 132 (by decide) (by decide)
  apply close 133 (by decide) (by decide)
  apply close 134 (by decide) (by decide)
  exact outerRead

private def matching := conj addLaw
  (conj (BlockView.first 130 131 127) (BlockView.first 133 134 127))

private theorem movePair : (imp BlockUnique.inputs BlockUnique.result).change 132 127 =
    imp matching BlockUnique.result := by
  have a := unchanged (BlockView.payload 145 139 151 143) 132 127 (by decide)
  have b := unchanged addLaw 132 127 (by decide)
  have c := unchanged BlockUnique.result 132 127 (by decide)
  simp [BlockUnique.inputs,matching,BlockView.first,BlockView.leftData,
    BlockView.observation,ex,conj,change,a,b,c]

private def secondPass : Rule matching BlockUnique.result := by
  have t := (Seq.mp.liftTree (Δ := []) (Tree.generalize 132 BlockUnique.derive)).inst 127 (by decide)
  rw [movePair] at t
  exact t.proof

private theorem sameDividend : (BlockView.first 130 131 126).change 126 127 =
    BlockView.first 130 131 127 := by
  have a := unchanged (BlockView.payload 145 139 151 143) 126 127 (by decide)
  simp [BlockView.first,BlockView.leftData,BlockView.observation,ex,conj,change,a]

private def innerRead : Rule (conj innerAt (conj addLaw (eq 126 127))) (eq 122 123) := by
  let H := conj innerAt (conj addLaw (eq 126 127))
  have h : Seq [H] H := Seq.top
  have y := h.first.second.second
  have x : Seq [H] (BlockView.first 130 131 127) := by
    rw [← sameDividend]
    exact eqMove h.second.second y.first (by decide)
  have d := (Seq.mp.liftTree secondPass).mp (Seq.pair h.second.first (Seq.pair x y.second))
  have e : Seq [H] (eq 122 134) := eqMove h.first.first d.second rfl
  have t : Seq [H] (eq 122 123) := eqMove h.first.second.first e rfl
  exact t.intro.proof

def recover : Rule (conj inner (conj addLaw (eq 126 127))) (eq 122 123) := by
  apply close 140 (by decide) (by decide)
  apply close 130 (by decide) (by decide)
  apply close 131 (by decide) (by decide)
  apply close 133 (by decide) (by decide)
  apply close 134 (by decide) (by decide)
  exact innerRead

private def joined : Rule (conj (conj outer inner) addLaw) (eq 122 123) := by
  let H := conj (conj outer inner) addLaw
  have h : Seq [H] H := Seq.top
  have e := (Seq.mp.liftTree agree).mp (Seq.pair h.first.first h.second)
  exact ((Seq.mp.liftTree recover).mp (Seq.pair h.first.second (Seq.pair h.second e))).intro.proof

def dataAt := ex 126 (ex 127 (conj outer inner))
def derive : Rule (conj dataAt addLaw) (eq 122 123) := by
  apply close 126 (by decide) (by decide)
  apply close 127 (by decide) (by decide)
  exact joined

#print axioms agree
#print axioms recover
#print axioms derive

end LTF.UD1.Nested
