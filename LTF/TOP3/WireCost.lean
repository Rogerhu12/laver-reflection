import LTF.TOP3.Leaf
import LTF.I.ReferenceInduction
import LTF.A.HoldsCollection

/-! Arithmetic for propagating a failed conclusion down the actual tape.
A mixed MP uses two consecutive applications and three earlier pieces.
Its cost fits the code of the enclosing row, including at nonstandard
indices. No new allowance is added to the original trial. -/

namespace LTF.TOP3.Wire
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {p t q r i d c : M}

def bill (a b : M) := S (S (add a b))

theorem succMono {a b : M} (h : le a b) : le (S a) (S b) :=
  succ_le_of_lt (lt_succ.mpr h)

theorem plusMono {a b u v : M} (l : le a u) (r : le b v) : le (add a b) (add u v) :=
  le_trans (add_le_add_right l _) (add_le_add_left r _)

theorem billOne (p : M) : le p (bill p p) :=
  le_trans (le_add_right _ _) (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))

theorem rowLow (q r : M) : le (num 2) (lineEntry q r) := by
  rw [numeral 1,numeral 0]
  have l : le (S (num 0)) (pair r (num 0)) := succ_le_of_lt (snd_lt_pair _ _)
  have k := succ_le_of_lt (lt_of_le_of_lt l (snd_lt_pair q _))
  exact le_trans k (le_of_lt (snd_lt_pair ..))

private theorem twice (p : M) : le (bill p p) (add (S (mul (num 2) p)) (S (mul (num 2) p))) := by
  rw [mul_comm,mul_two,add_succ,succ_add]
  exact succMono (succMono (le_add_right _ _))

theorem threePieces (q r p : M) : le (bill (bill p p) p) (row q r p) := by
  let u := S (mul (num 2) p)
  have b : le (bill p p) (add u u) := twice p
  have g : le (bill (bill p p) p) (add (add u u) (add u u)) := by
    have e : bill (bill p p) p = add (bill p p) (S (S p)) := by
      simp only [bill,add_succ]
    rw [e]
    exact plusMono b (le_trans (succMono (succMono (le_add_right _ _))) b)
  apply le_trans g
  have f : add (add u u) (add u u) = mul (pow (num 2) (num 2)) u := by
    rw [← num_pow,mul_comm]
    change add (add u u) (add u u) = mul u (num (2*2))
    rw [num_mul,← mul_assoc,mul_two,mul_two]
  rw [f]
  exact mul_le_mul_right (pow_le_pow_two (rowLow q r)) _

theorem singleLe (q r p : M) : le (row q r (num 0)) (row q r p) := by
  change le (pair (lineEntry q r) (num 0)) (pair (lineEntry q r) p)
  rw [pair,pair,mul_zero]
  exact mul_le_mul_left (succMono (zero_le _)) _

theorem segmentLe (h : Segment d t) : le t d := by
  obtain ⟨j,u,du,w,v,_,e⟩ := h
  have g := lt_succ.mp du.2.1
  rw [e] at g
  exact le_trans (le_add_right _ _) g

theorem rowHigh (q r p : M) : lt q (row q r p) :=
  lt_trans (lt_trans (fst_lt_pair _ _) (snd_lt_pair _ _)) (fst_lt_pair _ _)

theorem checkedLow (ok : Checked t q) : lt q t := by
  have h : Head t := checkedHead (ext t (ext q Fin.elim0)) (.var 0) (.var 1) ok
  cases h with
  | logic z _ _ _ _ | zf z _ _ | scheme z _ _ =>
    rw [← (Leaf.shorten ok rfl).1]
    exact rowHigh ..
  | mp z p i j a =>
    have e := (decompose (P := fun _ => True)
      (fun _ _ _ _ => True.intro) ⟨num 0,drops_start _⟩ ok rfl).1
    rw [e]
    exact rowHigh ..
  | gen z _ _ _ _ =>
    rw [(generalization ok rfl).1]
    exact rowHigh ..

omit [IsPA M] in
theorem checkedDef : Definable₂ (Checked (M := M)) := by
  unfold Definable₂ Checked
  apply Cutoff.dp_sat B.prfTE (fun e : Fin 2 → M => ext (e 0) (ext (e 1) Fin.elim0))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact dt_var 0
  refine Fin.cases ?_ (fun z => Fin.elim0 z) j
  exact dt_var 1

theorem segmentDef (d : M) : Definable (Segment d) := by
  have k := drops_def d
  unfold Segment Cut Span joinTape
  definable

#print axioms threePieces
#print axioms checkedDef
end LTF.TOP3.Wire
