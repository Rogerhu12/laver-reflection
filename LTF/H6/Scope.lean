import LTF.H6.Negative

/-! A uniform selector budget for doubletons. The new name must work
simultaneously at *every* height admitting the old valuation. -/
namespace LTF.H6.Scope
open Laver.Arith
open LTF.A.Model
open Names
open Diagonal (Lookup atom)
open Tower (cap selector eligible)
variable {M : Type} [Ops M] [IsPA M] {x y z s : M}

private theorem noHigh {t j : M} (small : lt t (pow (num 2) j)) :
    ¬ bit t j := by
  apply Comprehension.digit_zero
  refine ⟨num 0,t,small,?_⟩
  rw [mul_zero,zero_add,mul_zero,zero_add]

theorem leastBound {P : M → Prop} (dp : Definable P)
    (small : ∀ u, P u → lt u z)
    (spec : ∀ u, bit s u ↔ P u)
    (least : ∀ t, lt t s → ¬ (∀ u, bit t u ↔ bit s u)) :
    lt s (pow (num 2) z) := by
  obtain ⟨t,ht,read⟩ := comprehension dp z
  have same (u : M) : bit t u ↔ bit s u := by
    rw [spec]
    by_cases hu : lt u z
    · exact read u hu
    · exact iff_of_false
        (noHigh (lt_of_lt_of_le ht (pow_le_pow_two (le_of_not_lt hu))))
        (fun q => hu (small u q))
  exact lt_of_le_of_lt (le_of_not_lt (fun k => least t k same)) ht

def PairName (x y v : M) : Prop :=
  (∀ w, mem w v ↔ w = x ∨ w = y) ∧
  ∀ h, domain x h → domain y h → domain v h

/-- The code bound is derived separately for the numeral fallback and
the ordinary finite set. No special classification of other names is used. -/
theorem pairName (a : lt x z) (b : lt y z) : ∃ v, lt v (cap z) ∧ PairName x y v := by
  let P := fun w => w = x ∨ w = y
  have dp : Definable P := by unfold P; definable
  have small : ∀ u, P u → lt u z := by
    rintro u (rfl|rfl)
    · exact a
    · exact b
  obtain ⟨s,spec,least⟩ := code_of dp z small
  have bound := leastBound dp small spec least
  by_cases o : ∃ i k, ∀ w, bit s w ↔ predOf w i k
  · obtain ⟨i,k,eq⟩ := o
    obtain rfl := bounded_pred (s := z) (i := i) (k := k)
      (fun u p => small _ ((spec _).mp ((eq u).mpr p)))
    have kz : le k z := by
      apply le_of_not_lt
      intro l
      have u : predOf (ord (num 0) z) (num 0) k := ⟨_,_,rfl,.inr ⟨rfl,l⟩⟩
      exact lt_asymm (small _ ((spec _).mp ((eq _).mpr u))) (snd_lt_pair _ _)
    refine ⟨ord (num 0) k,?_,fun w => mem_ord.trans ((eq w).symm.trans (spec w)),
      fun h _ _ => finite_dom k h⟩
    rw [numeral_label]
    exact pair_lt_pair (zero_lt_succ _) (lt_trans (lt_succ.mpr kz) (lt_succ_self _))
  · refine ⟨bag s,?_,fun w => mem_bag.trans (spec w),?_⟩
    · apply pair_lt_pair
      · exact succ_lt_succ (mul_lt_mul_of_pos_left bound zero_lt_two)
      · rw [numeral 0]
        exact succ_lt_succ (zero_lt_succ _)
    · intro h dx dy
      obtain ⟨c,hx,u⟩ := dx
      obtain ⟨d,hy,v⟩ := dy
      obtain ⟨e,g,incBits⟩ := glue (h := h) (s := c) (t := d) u v
      have inside (w) (hw : bit s w) : bit e w := by
        rcases (spec w).mp hw with rfl|rfl
        · exact incBits _ (.inl hx)
        · exact incBits _ (.inr hy)
      exact addBag g ⟨o,least⟩ inside

theorem smallLabel {e j x : M} (y : M) (a : Lookup e j x) :
    lt x (S (S (add e y))) := by
  by_cases g : Gets e j x
  · obtain ⟨z,_,d⟩ := g
    have k := lt_of_lt_of_le (fst_lt_pair x z) (lt_succ.mp d.2.1)
    exact lt_trans (lt_trans (lt_of_lt_of_le k (le_add_right _ _)) (lt_succ_self _))
      (lt_succ_self _)
  · rw [(a g).2,numeral 0]
    exact succ_lt_succ (zero_lt_succ _)

/-- Any two labels occurring in the valuation have a permissible
doubleton. This includes a singleton and labels at missing positions. -/
theorem pairSelected (i c : M) {e j k : M} (a : Lookup e j x) (b : Lookup e k y) :
    ∃ v, Choice.chart selector i c e v ∧ PairName x y v := by
  obtain ⟨v,bv,hv⟩ := pairName (smallLabel c a) (smallLabel c b)
  refine ⟨v,(eligible i c e v).mpr ⟨lt_trans bv (Tower.lt_cap _),?_⟩,hv⟩
  intro h adm
  exact hv.2 h (adm _ _ a) (adm _ _ b)

/-- A Kuratowski pair with all three names admitted at the same time. -/
theorem orderedSelected (i c : M) {e j k : M} (a : Lookup e j x) (b : Lookup e k y) :
    ∃ r t v, Choice.chart selector i c e r ∧ Choice.chart selector i c e t ∧
      Choice.chart selector i c e v ∧ PairName x x r ∧ PairName x y t ∧ PairName r t v := by
  have ax := smallLabel c a
  have by' := smallLabel c b
  obtain ⟨r,br,hr⟩ := pairName ax ax
  obtain ⟨t,bt,ht⟩ := pairName ax by'
  obtain ⟨v,bv,hv⟩ := pairName br bt
  have dr : ∀ h, Assignment.Admissible (Tower.names h) e → domain r h :=
    fun h f => hr.2 h (f _ _ a) (f _ _ a)
  have dt : ∀ h, Assignment.Admissible (Tower.names h) e → domain t h :=
    fun h f => ht.2 h (f _ _ a) (f _ _ b)
  exact ⟨r,t,v,(eligible _ _ _ _).mpr ⟨lt_trans br (Tower.lt_cap _),dr⟩,
    (eligible _ _ _ _).mpr ⟨lt_trans bt (Tower.lt_cap _),dt⟩,
    (eligible _ _ _ _).mpr ⟨bv,fun h f => hv.2 h (dr h f) (dt h f)⟩,hr,ht,hv⟩

/-- The former small selector could not admit a container for a
large nonordinal. Here every internal name admits an actual container.
The witness remains in every domain supporting the same valuation. -/
theorem contained (h i j : M) (ne : j ≠ i) :
    Choice.Valid (Tower.names h) (Choice.chart selector)
      (Choice.negCode (atom 4 i (Choice.negCode (atom 1 j i)))) := by
  intro e adm
  obtain ⟨u,hu⟩ := Diagonal.existsLookup e j
  obtain ⟨v,w,t⟩ := pairSelected i (Choice.negCode (atom 1 j i)) hu hu
  have dx := adm _ _ hu
  have dv := t.2 h dx dx
  obtain ⟨a,k⟩ := Choice.nextExists e i v
  apply Choice.negate
  apply Choice.negativeAll (D := Tower.names h) (W := Choice.chart selector) dv w k
  apply Choice.negativeNeg
  apply Choice.positiveMem.mpr
  intro y z hy hz
  rw [Diagonal.unique hy (k.1.2 j ne u hu),Diagonal.unique hz k.1.1]
  exact (t.1 u).mpr (.inl rfl)

theorem containedPA {n : Nat} (h i j : Term n) :
    Proof [] (.imp (.neg (.eq j i)) (Choice.validF selector h
      (Choice.negativeT (Choice.atomT 4 i (Choice.negativeT (Choice.atomT 1 j i)))))) := by
  apply I.consequence
  intro A o a ρ _
  rw [sat,sat,sat,Choice.sat_valid,Choice.val_negative,Choice.val_atom,
    Choice.val_negative,Choice.val_atom]
  exact contained (val ρ h) (val ρ i) (val ρ j)

#print axioms pairName
#print axioms orderedSelected
#print axioms containedPA
end LTF.H6.Scope
