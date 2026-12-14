import LTF.TOP1.RankNames

/-! T1-R: actual bounded rank cuts in the new syntax.
No infinite stage or graph membership is assumed in these lemmas. -/
namespace LTF.TOP1.RankNames
open LTF.A.Model LTF.H6
open LTF.H6.Names (ord bag mem)
open LTF.TOP1.HeightCode
variable {M : Type} [Ops M] [IsPA M]

def Cut (i x : M) := ∃ v, Value Typed Seed x v ∧ mem v i

private theorem cutDefAux (R E : M → M → Prop) (hr : Definable₂ R)
    (he : Definable₂ E) (i : M) : Definable (fun x => ∃ v, R x v ∧ E v i) := by
  definable

theorem cutDef (i : M) : Definable (Cut i) :=
  cutDefAux _ _ rankDef FiniteGraph.memDef i

theorem cutTyped {i x : M} (h : Cut i x) : Typed x := by
  obtain ⟨_,h,_⟩ := h
  exact valueDomain h

theorem bitSmall {s b : M} (hs : lt s (pow (num 2) b)) {x : M}
    (hx : bit s x) : lt x b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨q,_,r,_,e⟩ := hx
  have large := le_trans (pow_le_pow_two (le_of_not_lt h))
    (le_trans (le_mul_of_pos_right (pow (num 2) x) (zero_lt_succ (mul (num 2) q)))
      (le_add_right (pair x q) r))
  rw [← e] at large
  exact (not_lt_of_le large hs)

theorem normalBound {s b : M} (normal : Names.normal s)
    (small : ∀ z, bit s z → lt z b) : lt s (pow (num 2) b) := by
  have dp : Definable (fun z => bit s z) := by unfold bit pair S; definable
  obtain ⟨t,ht,he⟩ := comprehension dp b
  have same : ∀ z, bit t z ↔ bit s z := fun z =>
    ⟨fun h => (he z (bitSmall ht h)).mp h, fun h => (he z (small z h)).mpr h⟩
  rcases lt_trichotomy s t with lt | eq | gt
  · exact lt_trans lt ht
  · exact eq ▸ ht
  · exact (normal.2 t gt same).elim

def Bounded (n : M) := ∃ b, ∀ x, Cut (ord (num 0) n) x → lt x b

private theorem boundedDefAux (R E : M → M → Prop) (hr : Definable₂ R)
    (he : Definable₂ E) : Definable (fun n => ∃ b, ∀ x,
      (∃ v, R x v ∧ E v (ord (num 0) n)) → lt x b) := by
  unfold Names.ord pair S
  definable

theorem finiteCutBound (n : M) : Bounded n := by
  apply induction_on n (boundedDefAux _ _ rankDef FiniteGraph.memDef)
  · exact ⟨num 0,fun x h => by obtain ⟨v,_,hv⟩ := h; exact (Names.zeroEmpty v hv).elim⟩
  · intro k ih
    obtain ⟨b,hb⟩ := ih
    let B := S (add (S (mul (num 2) (pow (num 2) b))) (S k))
    have hleft : lt (S (mul (num 2) (pow (num 2) b))) B :=
      lt_of_le_of_lt (le_add_right _ _) (lt_succ_self _)
    have hright : lt (S k) B :=
      lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
    have hzero : lt (num 0) B := zero_lt_succ _
    refine ⟨pair B B,?_⟩
    intro x hx
    obtain ⟨v,hv,vm⟩ := hx
    have dx := valueDomain hv
    rcases inspect dx with ⟨w,sw⟩ | ⟨s,rfl,normal,_⟩
    · have eq := rankUnique hv (valueSeed recipe dx sw)
      rw [eq] at vm
      rcases sw with ⟨i,j,rfl,rfl⟩ | ⟨i,j,hi,_,rfl⟩ | ⟨i,j,hi,_,rfl⟩ | ⟨j,_,_,rfl⟩
      · rcases Names.comparable.mp vm with h | ⟨rfl,h⟩
        · exact (not_lt_zero _ h).elim
        · rw [Names.numeral_label]
          exact pair_bound hzero (lt_trans h hright)
      · rcases Names.comparable.mp vm with h | ⟨e,_⟩
        · exact (not_lt_zero _ h).elim
        · exact (lt_irrefl _ (e ▸ hi)).elim
      · rcases Names.comparable.mp vm with h | ⟨e,_⟩
        · exact (not_lt_zero _ h).elim
        · exact (lt_irrefl _ (e ▸ hi)).elim
      · rcases Names.comparable.mp vm with h | ⟨e,_⟩
        · exact (not_lt_zero _ h).elim
        · exact (lt_irrefl _ (e ▸ zero_lt_succ j)).elim
    · have vle := (nextView (show NextCode (ord (num 0) k) (ord (num 0) (S k)) from ⟨_,_,rfl,rfl⟩) (valueOrd hv)).mp vm
      have sb : lt s (pow (num 2) b) := normalBound normal (fun z hz => by
        obtain ⟨w,hw,wm⟩ := (valueBag recipe hv).1 z hz
        have wk : mem w (ord (num 0) k) := by
          rcases vle with e | h
          · exact e ▸ wm
          · exact Names.transOrd h wm
        exact hb z ⟨w,hw,wk⟩)
      unfold bag
      apply pair_bound
      · exact lt_trans (succ_lt_succ (mul_lt_mul_of_pos_left sb zero_lt_two)) hleft
      · rw [numeral 0]
        exact lt_of_le_of_lt (succ_le_of_lt (mul_pos zero_lt_two (two_pow_pos b))) (lt_trans (lt_succ_self _) hleft)

theorem boundedRow {Q : M → Prop} (dq : Definable Q) (b : M)
    (small : ∀ z, Q z → lt z b) (typed : ∀ z, Q z → Typed z) :
    ∃ y, Typed y ∧ (∃ k, y = ord (num 0) k ∧ ∀ z, mem z y ↔ Q z) ∨
      Typed y ∧ ∃ s, y = bag s ∧ ∀ z, bit s z ↔ Q z := by
  obtain ⟨s,hs,minimal⟩ := Names.code_of dq b small
  by_cases h : ∃ i k, ∀ z, bit s z ↔ Names.predOf z i k
  · obtain ⟨i,k,hi⟩ := h
    have iz := Names.bounded_pred (fun z hz => small z ((hs z).mp ((hi z).mpr hz)))
    subst i
    exact ⟨ord (num 0) k,.inl ⟨typedSeed (.inl ⟨_,_,rfl,rfl⟩),k,rfl,
      fun z => Names.mem_ord.trans ((hi z).symm.trans (hs z))⟩⟩
  · exact ⟨bag s,.inr ⟨typedBag ⟨h,minimal⟩ (fun z hz => typed z ((hs z).mp hz)),s,rfl,hs⟩⟩

#print axioms finiteCutBound
#print axioms boundedRow
end LTF.TOP1.RankNames
