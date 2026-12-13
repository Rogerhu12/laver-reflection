import LTF.A.TapeSpec

/-!
# Digits of an internally coded sequence

Slots are numbered from the least significant digit.  The base and the
length may both be nonstandard in a model of PA.
-/
namespace LTF.A.Model.Sequence
variable {M : Type} [Ops M] [IsPA M]

theorem Read.unique {B c i v w : M} (ha : Read B c i v) (hb : Read B c i w) :
    v = w := by
  obtain ⟨hv,q,_,r,hr,ea⟩ := ha
  obtain ⟨hw,t,_,s,hs,eb⟩ := hb
  rw [add_comm r] at ea
  rw [add_comm s] at eb
  have eq := Comprehension.quotient_unique hr hs (ea.symm.trans eb)
  rw [add_comm v,add_comm w] at eq
  have qt := Comprehension.quotient_unique hv hw eq
  rw [qt] at eq
  exact add_left_cancel eq

private theorem read_mk {B c i v q r : M} (hb : lt (num 0) B) (hv : lt v B)
    (hr : lt r (pow B i)) (e : c = add r (mul (pow B i) (add v (mul B q)))) :
    Read B c i v := by
  refine ⟨hv,q,lt_succ.mpr ?_,r,hr,e⟩
  rw [e]
  exact le_trans (le_mul_of_pos_left hb q) (le_trans (le_add_left _ _)
    (le_trans (le_mul_of_pos_left (pow_pos hb i) _) (le_add_left _ _)))

theorem single {B x : M} (h : lt x B) :
    lt x (pow B (num 1)) ∧ Read B x (num 0) x := by
  constructor
  · rw [numeral 0,pow_succ,pow_zero,one_mul]
    exact h
  · refine ⟨h,num 0,zero_lt_succ _,num 0,?_,?_⟩
    · rw [pow_zero]
      exact zero_lt_one
    · rw [pow_zero,mul_zero,add_zero,one_mul,zero_add]

private theorem combine_lt {x y r t : M} (h : lt x r) (k : lt y t) :
    lt (add x (mul r y)) (mul r t) := by
  rw [add_comm]
  apply lt_of_lt_of_le (add_lt_add_left h _)
  rw [← mul_succ]
  exact mul_le_mul_left (succ_le_of_lt k) _

/-- The lower and higher blocks can be read back independently. -/
theorem append {B l c m t : M} (hb : lt (num 1) B) (hc : lt c (pow B l))
    (ht : lt t (pow B m)) :
    ∃ r, lt r (pow B (add l m)) ∧
      (∀ i, lt i l → ∀ v, Read B c i v → Read B r i v) ∧
      (∀ i v, Read B t i v → Read B r (add l i) v) := by
  have hp := lt_trans zero_lt_one hb
  refine ⟨add c (mul (pow B l) t),?_,?_,?_⟩
  · rw [pow_add]
    exact combine_lt hc ht
  · intro i hi v h
    obtain ⟨d,rfl⟩ := lt_iff_add.mp hi
    obtain ⟨hv,q,_,r,hr,rfl⟩ := h
    refine read_mk (q:=add q (mul (pow B d) t)) hp hv hr ?_
    rw [pow_add,pow_succ,mul_comm (pow B d) B,mul_assoc (pow B i),mul_assoc B,
      add_assoc r,← mul_add,add_assoc v,← mul_add]
  · intro i v h
    obtain ⟨hv,q,_,r,hr,rfl⟩ := h
    refine read_mk (q:=q) (r:=add c (mul (pow B l) r)) hp hv ?_ ?_
    · rw [pow_add]
      exact combine_lt hc hr
    · rw [pow_add,mul_add,← add_assoc,mul_assoc]

/-- Induct over the prefix length in the model. The source code need not
be bounded by the prefix capacity, only the output has this bound. -/
theorem widen {B C l c : M} (hb : lt (num 1) B) (hbc : le B C)
    (h : ∀ i, lt i l → ∃ v, Read B c i v) :
    ∃ t, lt t (pow C l) ∧ ∀ i, lt i l → ∀ v, Read B c i v → Read C t i v := by
  let P := fun j => (∀ i, lt i j → ∃ v, Read B c i v) →
    ∃ t, lt t (pow C j) ∧ ∀ i, lt i j → ∀ v, Read B c i v → Read C t i v
  have dp : Definable P := by
    unfold P Read S
    definable
  have hp := lt_of_lt_of_le hb hbc
  suffices f : P l from f h
  apply induction_on l dp
  · intro _
    exact ⟨num 0,pow_pos (lt_trans zero_lt_one hp) _,fun i hi =>
      False.elim (not_lt_zero i hi)⟩
  · intro j ih g
    obtain ⟨t,ht,f⟩ := ih (fun i h => g i (lt_trans h (lt_succ_self j)))
    obtain ⟨v,hv⟩ := g j (lt_succ_self j)
    obtain ⟨hs,hs'⟩ := single (lt_of_lt_of_le hv.1 hbc)
    obtain ⟨r,hr,al,ar⟩ := append hp ht hs
    refine ⟨r,hr,?_⟩
    intro i hi w hw
    rcases lt_succ.mp hi with k|rfl
    · exact al i k w (f i k w hw)
    · rw [hw.unique hv]
      simpa only [add_zero] using ar _ _ hs'

end LTF.A.Model.Sequence
