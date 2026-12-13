import LTF.H6.Free

/-! Normalize free variable names at a PA assignment. Bit set U records
the indices hidden by surrounding binders. Bound names are unchanged.
A free name is represented by the least *unbound* name of its value. -/
namespace LTF.H6.Aliases
open Laver.Arith
open LTF.A.Model
open Diagonal (Lookup)
open Choice (lookupF sat_lookup)
open Names.Code (digit sat_digit alt sat_alt)
variable {M : Type} [Ops M] {n : Nat}

def Same (e i j : M) := ∃ x, Lookup e i x ∧ Lookup e j x
def Allowed (u e i j : M) := i = j ∨ (¬ bit u i ∧ ¬ bit u j ∧ Same e i j)

def First (u e i j : M) :=
  Allowed u e i j ∧ ∀ k, lt k j → ¬ Allowed u e i k

def Adds (u i v : M) := ∀ j, bit v j ↔ bit u j ∨ j = i

def sameF (e i j : Term n) : Form n :=
  .ex (.and (lookupF e.lift i.lift (.var 0)) (lookupF e.lift j.lift (.var 0)))

def allowedF (u e i j : Term n) : Form n :=
  alt (.eq i j) (.and (.neg (digit u i)) (.and (.neg (digit u j)) (sameF e i j)))

def firstF (u e i j : Term n) : Form n :=
  .and (allowedF u e i j) (.all (.imp (.lt (.var 0) j.lift)
    (.neg (allowedF u.lift e.lift i.lift (.var 0)))))

def addsF (u i v : Term n) : Form n :=
  .all (.iff (digit v.lift (.var 0))
    (alt (digit u.lift (.var 0)) (.eq (.var 0) i.lift)))

variable [IsPA M] {u v e r i j k z a b : M}

theorem sat_first (ρ : Fin n → M) (u e i j : Term n) :
    sat ρ (firstF u e i j) ↔ First (val ρ u) (val ρ e) (val ρ i) (val ρ j) := by
  simp only [firstF,allowedF,sameF,sat_ex,sat_and,sat_alt,sat,sat_lookup,sat_digit,val_lift]
  <;> rfl

theorem sat_adds (ρ : Fin n → M) (u i v : Term n) :
    sat ρ (addsF u i v) ↔ Adds (val ρ u) (val ρ i) (val ρ v) := by
  simp only [addsF,sat,sat_iff,sat_alt,sat_digit,val_lift]
  <;> rfl

theorem fresh (u i : M) : ∃ v, Adds u i v := by
  let P := fun j => bit u j ∨ j = i
  have d : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨v,h,_⟩ := Names.code_of d (S (add u i)) (by
    rintro j (a|rfl)
    · exact lt_trans (lt_of_lt_of_le (Names.bit_lt a) (le_add_right _ _)) (lt_succ_self _)
    · exact lt_succ.mpr (le_add_left _ _))
  exact ⟨v,h⟩

theorem first (u e i : M) : ∃ j, First u e i j := by
  have d : Definable (Allowed u e i) := by
    unfold Definable Allowed Same
    apply dp_or
    · apply dp_eq <;> definable
    apply dp_and
    · apply dp_not; apply dp_bit <;> definable
    apply dp_and
    · apply dp_not; apply dp_bit <;> definable
    apply dp_ex
    apply dp_and <;> apply Assignment.dpLookup <;> definable
  exact Names.least d i (.inl rfl)

theorem Allowed.symm (h : Allowed u e i j) : Allowed u e j i := by
  rcases h with rfl|⟨a,b,x,hx,hy⟩
  · exact .inl rfl
  · exact .inr ⟨b,a,x,hy,hx⟩

theorem Allowed.trans (h : Allowed u e i j) (f : Allowed u e j k) :
    Allowed u e i k := by
  rcases h with rfl|⟨a,b,x,hx,hy⟩
  · exact f
  rcases f with rfl|⟨_,c,y,hz,hu⟩
  · exact .inr ⟨a,b,x,hx,hy⟩
  obtain rfl := Diagonal.unique hy hz
  exact .inr ⟨a,c,x,hx,hu⟩

theorem coincide (h : Allowed u e i j) (f : First u e i a) (g : First u e j b) : a = b := by
  rcases lt_trichotomy a b with r|r|r
  · exact (g.2 _ r (h.symm.trans f.1)).elim
  · exact r
  · exact (f.2 _ r (h.trans g.1)).elim

theorem unique (f : First u e i a) (g : First u e i b) : a = b :=
  coincide (.inl rfl) f g

theorem value (f : First u e i a) (g : Lookup e i z) : Lookup e a z := by
  rcases f.1 with rfl|⟨_,_,_,h,k⟩
  · exact g
  · rw [Diagonal.unique g h]
    exact k

theorem smaller (f : First u e i a) : le a i :=
  le_of_not_lt (fun h => f.2 _ h (.inl rfl))

/-- The free-name quotient is stable when passing below a binder.
The newly set binder variable was protected on both sides. -/
theorem through (h : Adds u k v) (g : Assignment.Change e k z r)
    (f : Allowed v e i j) : Allowed u r i j := by
  rcases f with rfl|⟨a,b,x,hx,hy⟩
  · exact .inl rfl
  · have hu : ∀ y, ¬ bit v y → (¬ bit u y) ∧ y ≠ k := fun y d =>
      And.intro (fun p => d ((h y).mpr (.inl p))) (fun p => d ((h y).mpr (.inr p)))
    have l := hu i a
    have m := hu j b
    exact .inr ⟨l.1,m.1,x,g.2 _ l.2 _ hx,g.2 _ m.2 _ hy⟩

theorem below (h : Adds u k v) (g : Assignment.Change e k z r)
    (f : First v e i j) (l : First u r i a) (m : First u r j b) : a = b :=
  coincide (through h g f.1) l m

theorem normalizePA (u e i : Term n) :
    Proof [] (.ex (firstF u.lift e.lift i.lift (.var 0))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat_ex]
  obtain ⟨j,h⟩ := first (val ρ u) (val ρ e) (val ρ i)
  refine ⟨j,?_⟩
  rw [sat_first,val_lift,val_lift,val_lift]
  exact h

#print axioms normalizePA
#print axioms below
end LTF.H6.Aliases
