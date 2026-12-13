import LTF.A.Comprehension
import LTF.A.DefTerm
import LTF.A.SubRelation

/-!
# Joining supports for numeral substitution

All support codes and judgments live in an arbitrary model of PA.
Comprehension over a bounded interval realizes both union and insertion.
The relation that a judgment is supported is monotone in the set of
available premises. Inserting a conclusion preserves local validity
because every newly marked index is exactly the index of that conclusion.
-/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M] {s t k x d y a : M}

def Incl (s t : M) := ∀ {k x d y}, Has s k x d y → Has t k x d y

theorem Two.mono {k l r j : Nat} (e : Incl s t) (h : Two s k l r j x d y) :
    Two t k l r j x d y := by
  obtain ⟨u,v,w,z,hx,hy,h1,h2⟩ := h
  exact ⟨u,v,w,z,hx,hy,e h1,e h2⟩

theorem Step.mono (e : Incl s t) (h : Step a s k x d y) : Step a t k x d y := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · refine .inl ⟨rfl, ?_⟩
    rcases h with h | ⟨i,z,hx,hy,mz⟩
    · exact .inl h
    · exact .inr ⟨i,z,hx,hy,e mz⟩
  · refine .inr (.inl ⟨rfl, ?_⟩)
    rcases h with ⟨i,hx,hi⟩ | h | ⟨u,v,hx,hy,mv⟩ | h | h | h
    · refine .inl ⟨i,hx,?_⟩
      rcases hi with h | ⟨j,z,hj,hz,mz⟩
      · exact .inl h
      · exact .inr ⟨j,z,hj,hz,e mz⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨u,v,hx,hy,e mv⟩))
    · exact .inr (.inr (.inr (.inl (h.mono e))))
    · exact .inr (.inr (.inr (.inr (.inl (h.mono e)))))
    · exact .inr (.inr (.inr (.inr (.inr (h.mono e)))))
  · refine .inr (.inr ⟨rfl, ?_⟩)
    rcases h with h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.mono e))
    · exact .inr (.inr (.inl (h.mono e)))
    · exact .inr (.inr (.inr (.inl (h.mono e))))
    · exact .inr (.inr (.inr (.inr (.inl (h.mono e)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (h.mono e))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (h.mono e))))))

variable [IsPA M]

theorem bit_lt {i : M} (h : bit s i) : lt i s := by
  obtain ⟨q,_,r,_,rfl⟩ := h
  exact lt_of_lt_of_le (fst_lt_pair i q) (le_add_right _ _)

theorem bit_bound {i b : M} (hs : lt s (pow (num 2) b)) (h : bit s i) : lt i b := by
  obtain ⟨q,_,r,_,rfl⟩ := h
  have hle : le (pow (num 2) i) (add (pair i q) r) :=
    le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)
  exact Classical.byContradiction fun g =>
    not_lt_of_le (pow_le_pow_two (le_of_not_lt g)) (lt_of_le_of_lt hle hs)

theorem bounded_bits {P : M → Prop} (dP : Definable P) (b : M)
    (hP : ∀ i, P i → lt i b) : ∃ r, ∀ i, bit r i ↔ P i := by
  obtain ⟨r,hr,h⟩ := comprehension dP b
  exact ⟨r,fun i => ⟨fun hi => (h i (bit_bound hr hi)).mp hi,
    fun p => (h i (hP i p)).mpr p⟩⟩

theorem bit_union (s t : M) : ∃ r, ∀ i, bit r i ↔ bit s i ∨ bit t i := by
  apply bounded_bits (P := fun i => bit s i ∨ bit t i)
    (dp_or (dp_bit (dt_const s) (dt_var 0)) (dp_bit (dt_const t) (dt_var 0))) (add s t)
  rintro i (h|h)
  · exact lt_of_lt_of_le (bit_lt h) (le_add_right _ _)
  · exact lt_of_lt_of_le (bit_lt h) (le_add_left _ _)

theorem bit_insert (s x : M) : ∃ r, ∀ i, bit r i ↔ bit s i ∨ i = x := by
  apply bounded_bits (P := fun i => bit s i ∨ i = x)
    (dp_or (dp_bit (dt_const s) (dt_var 0)) (dp_eq (dt_var 0) (dt_const x))) (add s (S x))
  rintro i (h|rfl)
  · exact lt_of_lt_of_le (bit_lt h) (le_add_right _ _)
  · exact lt_of_lt_of_le (lt_succ_self _) (le_add_left _ _)

theorem Valid.union (hs : Valid a s) (ht : Valid a t) :
    ∃ r, Valid a r ∧ Incl s r ∧ Incl t r := by
  obtain ⟨r,hr⟩ := bit_union s t
  have left : Incl s r := fun h => (hr _).mpr (.inl h)
  have right : Incl t r := fun h => (hr _).mpr (.inr h)
  refine ⟨r,?_,left,right⟩
  intro k x d y h
  rcases (hr _).mp h with e|e
  · exact (hs _ _ _ _ e).mono left
  · exact (ht _ _ _ _ e).mono right

theorem leaf (a : M) : Valid a (num 0) :=
  fun _ _ _ _ h => False.elim (not_lt_zero _ (bit_lt h))

theorem key_inj {k' x' d' y' : M} (e : key k x d y = key k' x' d' y') :
    k = k' ∧ x = x' ∧ d = d' ∧ y = y' := by
  obtain ⟨hk,e⟩ := pair_inj e
  obtain ⟨hx,e⟩ := pair_inj e
  exact ⟨hk,hx,pair_inj e⟩

theorem emit (hs : Valid a s) (st : Step a s k x d y) : Cert a k x d y := by
  obtain ⟨r,hr⟩ := bit_insert s (key k x d y)
  have sub : Incl s r := fun h => (hr _).mpr (.inl h)
  refine ⟨r,?_,(hr _).mpr (.inr rfl)⟩
  intro l u e v h
  rcases (hr _).mp h with q | q
  · exact (hs _ _ _ _ q).mono sub
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := key_inj q
    exact st.mono sub

theorem emitTwo {k l r j i : Nat} {u v w z : M}
    (hx : Cert a (num l) u d w) (hy : Cert a (num r) v (add d (num j)) z)
    (rule : ∀ s, Two s k l r j (node k u v) d (node k w z) →
      Step a s (num i) (node k u v) d (node k w z)) :
    Cert a (num i) (node k u v) d (node k w z) := by
  obtain ⟨s,hs,ms⟩ := hx
  obtain ⟨t,ht,mt⟩ := hy
  obtain ⟨b,hb,left,right⟩ := hs.union ht
  exact emit hb (rule b ⟨u,v,w,z,rfl,rfl,left ms,right mt⟩)

end LTF.A.Model.Inst
