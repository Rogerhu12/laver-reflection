import LTF.DESCENT.SampleBudget

/-! Both masks are read at one common cutoff, so the numerical
certificate can be kept unchanged when passing to the trace. -/
namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOP2.Branch
variable {M : Type} [Ops M] [IsPA M] {V F V' F' : M → Prop} {b u : M}

theorem Sample.transfer
    (h : Sample b (Trial.E V') (Trial.R V') (fun c e => F' (pair c e)) u)
    (rv : ∀ i, lt i (budget b) → (V i ↔ V' i))
    (rf : ∀ i, lt i (budget b) → (F i ↔ F' i)) :
    Sample b (Trial.E V) (Trial.R V) (fun c e => F (pair c e)) u where
  block i hi := (rv _ (blockLow hi)).trans (h.block i hi)
  unique := h.unique
  zero := h.zero
  succ := h.succ
  act := h.act
  eq i j hi hj n m p q := (rv _ (eqLow hi hj)).trans (h.eq i j hi hj n m p q)
  below i j hi hj m q := (rv _ (memLow hi hj)).trans (h.below i j hi hj m q)
  truth c e hc he a t := (rf _ (pairLow hc he)).trans (h.truth c e hc he a t)
  find := by
    intro t x c e tag hx hc he hw a v tu j hit
    obtain ⟨r,z⟩ := h.find t x c e tag hx hc he hw a v tu j hit
    exact ⟨(rv _ (memLow hw hx)).mpr r,z⟩

theorem lateSample
    (tr : ∀ n, ∃ k V' F', lt n k ∧ Q k V' F' ∧
      (∀ i, lt i n → (V i ↔ V' i)) ∧ (∀ i, lt i n → (F i ↔ F' i))) :
    Late (fun k u => Sample k (Trial.E V) (Trial.R V) (fun c e => F (pair c e)) u) := by
  intro n
  obtain ⟨k,V',F',high,⟨u,h⟩,rv,rf⟩ := tr (budget (S n))
  exact ⟨S n,u,lt_succ_self n,Sample.transfer (h _ high) rv rf⟩

#print axioms lateSample
end LTF.DESCENT.Readout
