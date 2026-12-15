import LTF.H6.Assignment
import LTF.RULES.Definable3

/-! Definable countable recursion with a serial transition, over the
whole arithmetic model. A history for a stage needs only one code.
Least witnesses are taken among codes, also when names are redundant. -/
namespace LTF.CHOICE.Chain
open LTF.A.Model LTF.H6 LTF.RULES
open Diagonal (Lookup existsLookup unique)

variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → M → Prop} {a t i n x y : M}

def First (R : M → M → M → Prop) (i x y : M) :=
  R i x y ∧ ∀ z, lt z y → ¬ R i x z

theorem First.unique {z : M} (p : First R i x y) (q : First R i x z) : y = z := by
  rcases lt_trichotomy y z with h|h|h
  · exact (q.2 _ h p.1).elim
  · exact h
  · exact (p.2 _ h q.1).elim

def History (R : M → M → M → Prop) (a n t : M) :=
  Lookup t (num 0) a ∧ ∀ i, lt i n → ∃ x y, Lookup t i x ∧ Lookup t (S i) y ∧ First R i x y

def Term (R : M → M → M → Prop) (a n x : M) :=
  ∃ t, History R a n t ∧ Lookup t n x

omit [IsPA M] in
theorem firstDef (d : Definable₃ R) : Definable₃ (First R) := by
  unfold Definable₃ First
  apply dp_and
  · apply app₃ d <;> definable
  apply dp_all
  apply dp_imp
  · definable
  apply dp_not
  apply app₃ d <;> definable

theorem termDef (d : Definable₃ R) (a : M) : Definable₂ (Term R a) := by
  unfold Definable₂ Term History
  apply dp_ex
  apply dp_and
  · apply dp_and
    · apply Assignment.dpLookup <;> definable
    apply dp_all
    apply dp_imp
    · definable
    apply dp_ex
    apply dp_ex
    apply dp_and
    · apply Assignment.dpLookup <;> definable
    apply dp_and
    · unfold S
      apply Assignment.dpLookup <;> definable
    apply app₃ (firstDef d) <;> definable
  apply Assignment.dpLookup <;> definable

theorem start (a : M) (R : M → M → M → Prop) : Term R a (num 0) a :=
  ⟨pair a (num 0),⟨Assignment.first _ _,fun _ h => (not_lt_zero _ h).elim⟩,
    Assignment.first _ _⟩

theorem initial (p : Term R a (num 0) x) : x = a := by
  obtain ⟨_,h,k⟩ := p
  exact unique k h.1

theorem next : Term R a (S n) y ↔ ∃ x, Term R a n x ∧ First R n x y := by
  constructor
  · rintro ⟨u,h,v⟩
    obtain ⟨b,c,k,l,e⟩ := h.2 n (lt_succ_self _)
    rw [unique v l]
    exact ⟨b,⟨u,⟨h.1,fun j hj => h.2 j (lt_trans hj (lt_succ_self _))⟩,k⟩,e⟩
  rintro ⟨b,⟨u,h,v⟩,e⟩
  obtain ⟨w,s,m⟩ := Assignment.replaceName (S n) y u
  have old {j z : M} (p : le j n) (k : Lookup u j z) : Lookup w j z :=
    m j (by
      intro eq
      have e : lt j (S n) := lt_succ.mpr p
      rw [eq] at e
      exact lt_irrefl _ e) z k
  refine ⟨w,⟨old (zero_le _) h.1,?_⟩,s⟩
  intro j hj
  rcases lt_succ.mp hj with bnd | rfl
  · obtain ⟨c,f,k,l,r⟩ := h.2 j bnd
    exact ⟨c,f,old (.inl bnd) k,old (succ_le_of_lt bnd) l,r⟩
  exact ⟨b,y,old (le_refl _) v,s,e⟩

theorem single (d : Definable₃ R) (p : Term R a n x) (q : Term R a n y) : x = y := by
  have dt := termDef d a
  let U (j : M) := ∀ b c, Term R a j b → Term R a j c → b = c
  have du : Definable U := by
    unfold Definable U
    apply dp_all
    apply dp_all
    exact dp_imp (app₂ dt (dt_var 2) (dt_var 1))
      (dp_imp (app₂ dt (dt_var 2) (dt_var 0)) (dp_eq (dt_var 1) (dt_var 0)))
  suffices U n from this x y p q
  apply induction_on n du
  · exact fun _ _ l r => (initial l).trans (initial r).symm
  intro j ih b c l r
  obtain ⟨v,u,h⟩ := next.mp l
  obtain ⟨w,t,k⟩ := next.mp r
  rw [ih v w u t] at h
  exact h.unique k

theorem total (d : Definable₃ R) (serial : ∀ i x, ∃ y, R i x y) (a n : M) :
    ∃ x, Term R a n x := by
  have dt := termDef d a
  apply induction_on (P := fun i => ∃ x, Term R a i x) n (by
    unfold Definable
    apply dp_ex
    exact app₂ dt (dt_var 1) (dt_var 0))
  · exact ⟨a,start _ _⟩
  rintro i ⟨b,p⟩
  have ds : Definable (R i b) := by
    unfold Definable
    apply app₃ d <;> definable
  obtain ⟨u,h⟩ := serial i b
  obtain ⟨c,k⟩ := Names.least ds u h
  exact ⟨c,next.mpr ⟨b,p,k⟩⟩

#print axioms total
end LTF.CHOICE.Chain
