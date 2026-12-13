import LTF.A.FormationModel

/-!
# Simultaneous induction for the internal syntax tests

The two induction predicates have arguments (code, scope). They need only
be definable with parameters, without any bound on the witnesses to their
defining formulas. Comprehension is applied to the two sets of judgments.
-/
namespace LTF.A.Model.Grammar
variable {M : Type} [Ops M]

/-- Closure under the term and bounded formula constructors. -/
structure Rules (T F : M → M → Prop) : Prop where
  zero : ∀ i, T (node 1 (num 0) (num 0)) i
  var : ∀ i x, lt x i → T (node 0 x (num 0)) i
  succ : ∀ i x, T x i → T (node 2 x (num 0)) i
  add : ∀ i x y, T x i → T y i → T (node 3 x y) i
  mul : ∀ i x y, T x i → T y i → T (node 4 x y) i
  pow : ∀ i x y, T x i → T y i → T (node 5 x y) i
  bot : ∀ i, F (node 10 (num 0) (num 0)) i
  eq : ∀ i x y, T x i → T y i → F (node 6 x y) i
  ltF : ∀ i x y, T x i → T y i → F (node 7 x y) i
  imp : ∀ i x y, F x i → F y i → F (node 8 x y) i
  conj : ∀ i x y, F x i → F y i → F (node 9 x y) i
  all : ∀ i x y, T x i → F y (S i) → F (node 11 x y) i
  ex : ∀ i x y, T x i → F y (S i) → F (node 12 x y) i

variable [IsPA M] {B s u p a : M} {T F : M → M → Prop}

theorem Rules.closed (r : Rules T F)
    (tm : ∀ c i, lt c B → lt i B → (mark s c i ↔ T c i))
    (fm : ∀ c i, lt c B → lt i B → (mark u c i ↔ F c i)) :
    Closed B s u := by
  intro c hc i hi hci x hx y hy
  have hxB := lt_trans hx hc
  have hyB := lt_trans hy hc
  have hs : lt (S i) B :=
    lt_of_le_of_lt (succ_le_of_lt (lt_add_of_pos_left (lt_of_le_of_lt (zero_le x) hx) i)) hci
  constructor
  · intro h
    apply (tm c i hc hi).mpr
    rw [TermStep,tm x i hxB hi,tm y i hyB hi] at h
    rcases h with rfl | ⟨h,rfl⟩ | ⟨l,rfl | ⟨g,rfl | rfl | rfl⟩⟩
    · exact r.zero _
    · exact r.var _ _ h
    · exact r.succ _ _ l
    · exact r.add _ _ _ l g
    · exact r.mul _ _ _ l g
    · exact r.pow _ _ _ l g
  · intro h
    apply (fm c i hc hi).mpr
    rw [BdStep,tm x i hxB hi,tm y i hyB hi,fm x i hxB hi,fm y i hyB hi,
      fm y (S i) hyB hs] at h
    rcases h with rfl | ⟨⟨l,g⟩,rfl | rfl⟩ | ⟨⟨l,g⟩,rfl | rfl⟩ | ⟨⟨l,g⟩,rfl | rfl⟩
    · exact r.bot _
    · exact r.eq _ _ _ l g
    · exact r.ltF _ _ _ l g
    · exact r.imp _ _ _ l g
    · exact r.conj _ _ _ l g
    · exact r.all _ _ _ l g
    · exact r.ex _ _ _ l g

/-- Eliminate recognition without decoding an internal code to a Lean tree. -/
theorem Recognized.induction (h : Recognized B p a) (hp : lt p B) (ha : lt a B)
    (dT : Definable₂ T) (dF : Definable₂ F) (r : Rules T F) : F p a := by
  obtain ⟨s,hs,tm⟩ := square dT B
  obtain ⟨u,hu,fm⟩ := square dF B
  exact (fm p a hp ha).mp (h s hs u hu (r.closed tm fm))

theorem formed_induction {b l : M} (h : Formed b l)
    (dT : Definable₂ T) (dF : Definable₂ F) (r : Rules T F) :
    ∃ d p, b = pair d p ∧ F p (add l d) := by
  obtain ⟨d,hd,p,hp,e,g⟩ := formed_iff.mp h
  have hq := lt_of_lt_of_le hp (le_trans (le_add_right b b) (le_add_right _ l))
  have hi := add_lt_add_right (lt_of_lt_of_le hd (le_add_right b b)) l
  rw [add_comm d l] at hi
  exact ⟨d,p,e,g.induction hq hi dT dF r⟩

end LTF.A.Model.Grammar
