import LTF.A.FormationInduction
import LTF.A.AssignmentAccess
import LTF.A.SubTotal

/-!
# Substitution on internal syntax

At scope i we require a derivation for every d with i = l + d. Thus the
number of protected variables is recovered from the scope. In the step
for a bounded quantifier the first child stays at d and the second uses
d + 1. The support and the result need not lie below the syntax cutoff.
-/
namespace LTF.A.Model.Inst
variable {M : Type} [Ops M] [IsPA M] {a l c x y i d : M}

def Produces (a l : M) (k : Nat) (c i : M) : Prop :=
  ∀ d, i = add l d → ∃ y, Cert a (num k) c d y

theorem produces_def (a l : M) (k : Nat) : Definable₂ (Produces a l k) := by
  unfold Definable₂ Produces Cert
  apply dp_all
  apply dp_imp
  · exact dp_eq (dt_var _) (dt_add (dt_const _) (dt_var _))
  apply dp_ex
  apply dp_ex
  apply dp_and
  · exact app₁ (valid_def a) (dt_var 0)
  · unfold Has key
    exact dp_bit (dt_var _) (dt_pair (dt_const _)
      (dt_pair (dt_var _) (dt_pair (dt_var _) (dt_var _))))

/-- Any slot in the original scope is either bound or indexes the actual
assignment. This is valid also when one of the two intervals is empty. -/
theorem split_slot (h : lt x (add l d)) :
    lt x d ∨ ∃ j, lt j l ∧ x = add d j := by
  by_cases hxd : lt x d
  · exact .inl hxd
  right
  have sub : ∃ j, x = add d j := by
    rcases le_of_not_lt hxd with h'|h'
    · obtain ⟨j,hj⟩ := lt_iff_add.mp h'
      exact ⟨S j,hj⟩
    · exact ⟨num 0,by rw [add_zero,h']⟩
  obtain ⟨j,hj⟩ := sub
  refine ⟨j,?_,hj⟩
  rw [hj,add_comm l d] at h
  exact Classical.byContradiction fun hn =>
    not_lt_of_le (add_le_add_left (le_of_not_lt hn) d) h

theorem produces_var (h : Drops a l (num 0)) (hx : lt x i) :
    Produces a l 1 (node 0 x (num 0)) i := by
  rintro d rfl
  rcases split_slot hx with hb | ⟨j,hj,eq⟩
  · exact ⟨_,emit (leaf _) (.inr (.inl ⟨rfl,.inl ⟨x,rfl,.inl ⟨hb,rfl⟩⟩⟩))⟩
  · obtain ⟨z,hz⟩ := get_of_drop h hj
    obtain ⟨v,s,hs,hv⟩ := numeral_total a d z
    exact ⟨v,emit hs (.inr (.inl ⟨rfl,.inl ⟨x,rfl,.inr ⟨j,z,eq,hz,hv⟩⟩⟩))⟩

/-- The only possible increments are zero and one. Writing the invariant
with addition gives one rule for both, using associativity at the binder. -/
theorem produces_two {k r t j out : Nat}
    (left : Produces a l r x i) (right : Produces a l t y (add i (num j)))
    (rule : ∀ s d w z, Two s k r t j (node k x y) d (node k w z) →
      Step a s (num out) (node k x y) d (node k w z)) :
    Produces a l out (node k x y) i := by
  rintro d rfl
  obtain ⟨w,hx⟩ := left d rfl
  obtain ⟨z,hy⟩ := right (add d (num j)) (add_assoc ..)
  exact ⟨node k w z,emitTwo hx hy (fun s => rule s d w z)⟩

theorem produces_binary {k r out : Nat}
    (left : Produces a l r x i) (right : Produces a l r y i)
    (rule : ∀ s d w z, Two s k r r 0 (node k x y) d (node k w z) →
      Step a s (num out) (node k x y) d (node k w z)) :
    Produces a l out (node k x y) i :=
  produces_two left (by rw [add_zero]; exact right) rule

theorem substitution_rules (h : Drops a l (num 0)) :
    Grammar.Rules (Produces a l 1) (Produces a l 2) where
  zero _ _ _ := ⟨_,emit (leaf _) (.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩
  var _ _ hx := produces_var h hx
  succ _ _ left d e := by
    obtain ⟨v,s,hs,hv⟩ := left d e
    exact ⟨_,emit hs (.inr (.inl ⟨rfl,.inr (.inr (.inl ⟨_,v,rfl,rfl,hv⟩))⟩))⟩
  add _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl q)))⟩)
  mul _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl q))))⟩)
  pow _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr q))))⟩)
  bot _ _ _ := ⟨_,emit (leaf _) (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩))⟩
  eq _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inl q)⟩)
  ltF _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inr (.inl q))⟩)
  imp _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl q)))⟩)
  conj _ _ _ t u := produces_binary t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl q))))⟩)
  all _ _ _ t u := produces_two (j:=1) t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl q)))))⟩)
  ex _ _ _ t u := produces_two (j:=1) t u fun _ _ _ _ q =>
    .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr q)))))⟩)

/-- The source prefix length is used as the initial protected depth. -/
theorem internal_total {b : M} (h : Drops a l (num 0)) (hb : Formed b l) :
    ∃ d x y, b = pair d x ∧ Cert a (num 2) x d y := by
  obtain ⟨d,x,e,f⟩ := Grammar.formed_induction hb (produces_def a l 1)
    (produces_def a l 2) (substitution_rules h)
  obtain ⟨y,hy⟩ := f d rfl
  exact ⟨d,x,y,e,hy⟩

end LTF.A.Model.Inst
