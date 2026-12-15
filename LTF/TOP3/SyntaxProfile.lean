import LTF.TOP3.SyntaxPlace

/-! A finite table records constructor tags and equality between
positions. The size depends on the path bound alone. A variable
with an arbitrarily high number costs the same as any other. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open LTF.LA2.Checker
variable {M : Type} [Ops M] [IsPA M] {N : Nat}
  {m c a i j t p q n r : M}
  {u v w : (Fin N → M) → M}

def AtPos (c i x : M) := ∃ n p, pair n p = i ∧ visit c n p = x

theorem dpPos (a : DT u) (b : DT v) (d : DT w) :
    DP (fun e => AtPos (u e) (v e) (w e)) := by
  have f : Definable₄ (fun c i x (_ : M) => AtPos c i x) := by
    unfold Definable₄ AtPos
    apply dp_ex
    apply dp_ex
    apply dp_and
    · apply dp_eq
      · exact dt_pair (dt_var 1) (dt_var 0)
      exact dt_var 3
    exact visitDef (dt_var 2) (dt_var 1) (dt_var 0) (dt_var 4)
  exact app₄ (R := fun c i x (_ : M) => AtPos c i x) f a b d (dt_const (num 0))

def Shape (x j : M) :=
  (j = num 0 ∧ ∃ u v, x = equal u v) ∨
  (j = num 1 ∧ ∃ u v, x = LTF.H.pack 1 [u,v]) ∨
  (j = num 2 ∧ ∃ u, x = opposite u) ∨
  (j = num 3 ∧ ∃ u v, x = arrow u v) ∨
  (j = num 4 ∧ ∃ u v, x = quant u v)

omit [IsPA M] in
theorem shapeDef : Definable₂ (Shape (M := M)) := by
  unfold Definable₂ Shape equal opposite arrow quant LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dt_pair
    | apply dt_const
    | apply dt_var

def Entry (c i j : M) :=
  ∃ x, AtPos c i x ∧ ((lt j (num 5) ∧ Shape x j) ∨
    ∃ k, j = add (num 5) k ∧ AtPos c k x)

theorem entryDef (c : M) : Definable₂ (Entry c) := by
  have f := shapeDef (M := M)
  unfold Definable₂ Entry
  repeat' first
    | apply dpPos
    | apply app₂ f
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

def box (m : M) := add (num 5) (window m)
def count (m : M) := pow (num 2) (pair (box m) (box m))
def Records (m c t : M) := lt t (count m) ∧
  ∀ i j, lt i (box m) → lt j (box m) → (mark t i j ↔ Entry c i j)

theorem recordsDef (m : M) : Definable₂ (Records m) := by
  have f := shapeDef (M := M)
  unfold Definable₂ Records Entry
  repeat' first
    | apply dpPos
    | apply app₂ f
    | apply dp_mark
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_and
    | apply dp_iff
    | apply dp_or
    | apply dp_lt
    | apply dp_eq
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem records (m c : M) : ∃ t, Records m c t := square (entryDef c) (box m)

theorem atPairPos (c n p x : M) : AtPos c (pair n p) x ↔ visit c n p = x := by
  constructor
  · rintro ⟨i,j,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact h
  exact fun h => ⟨_,_,rfl,h⟩

theorem readTag (a : Records m c t) (h : Place m n p) (small : lt i (num 5)) :
    mark t (pair n p) i ↔ Shape (visit c n p) i := by
  rw [a.2 _ _ (lt_of_lt_of_le h.index (le_add_left ..))
    (lt_of_lt_of_le small (le_add_right ..))]
  constructor
  · rintro ⟨x,b,⟨_,k⟩|⟨v,e,_⟩⟩
    · rw [(atPairPos ..).mp b]
      exact k
    rw [e] at small
    exact (not_lt_of_le (le_add_right ..) small).elim
  exact fun b => ⟨_,(atPairPos ..).mpr rfl,.inl ⟨small,b⟩⟩

theorem readEquality (a : Records m c t) (h : Place m n p) (l : Place m r q) :
    mark t (pair n p) (add (num 5) (pair r q)) ↔ visit c n p = visit c r q := by
  rw [a.2 _ _ (lt_of_lt_of_le h.index (le_add_left ..)) (add_lt_add_left l.index _)]
  constructor
  · rintro ⟨x,b,⟨bad,_⟩|⟨v,e,g⟩⟩
    · exact (not_lt_of_le (le_add_right ..) bad).elim
    have eq := add_left_cancel e
    subst v
    exact ((atPairPos ..).mp b).trans ((atPairPos ..).mp g).symm
  exact fun b => ⟨_,(atPairPos ..).mpr b,.inr ⟨_,rfl,(atPairPos ..).mpr rfl⟩⟩

#print axioms records
#print axioms recordsDef
#print axioms readEquality
end LTF.TOP3.Command.Syntax
