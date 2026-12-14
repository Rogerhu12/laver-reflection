import LTF.TOP3.NameDepth
import LTF.TOP3.FiberDigits

/-! T3-R. Existence of a common bound for all names of bounded
depth and label range. The proof uses induction in the PA model,
so the depth parameter need not be a numeral. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}

open LTF.TOP3.Trial.Binary (digits remainder)
variable [IsPA M]

private theorem bitBelow (b₀ : lt b (pow (num 2) k)) (h : bit b i) : lt i k := by
  obtain ⟨q,_,x,_,e⟩ := h
  have a : le (pow (num 2) i) b := by
    rw [e,pair]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)
  apply Classical.byContradiction
  intro n
  exact not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt n)) a) b₀

theorem wordBound (h : ∀ i, bit s i → lt i d) : lt s (pow (num 2) d) := by
  obtain ⟨v,r⟩ := remainder d s
  have eq : s = v := by
    apply digits (lt_two_pow_self _) (lt_of_le_of_lt r.below (lt_two_pow_self _))
    intro i _
    by_cases b : lt i d
    · exact r.keeps b
    exact ⟨fun p => (b (h i p)).elim,fun p => (b (bitBelow r.1 p)).elim⟩
  rw [eq]
  exact r.1

noncomputable def ordBound (u : M) := pair (mul (num 2) u) (width u)
def bagBound (b : M) := pair (S (mul (num 2) (pow (num 2) b))) (S (num 1))

theorem smallOrd (p : lt i u) (q : Fits u k) : lt (ord i k) (ordBound u) :=
  pair_lt_pair (mul_lt_mul_of_pos_left p zero_lt_two) (fits_iff.mp q)

theorem smallBag (h : ∀ i, bit s i → lt i b) : lt (bag s) (bagBound b) :=
  pair_lt_pair (succ_lt_succ (mul_lt_mul_of_pos_left (wordBound h) zero_lt_two))
    (lt_succ_self _)

theorem depthBound (u d : M) : ∃ b, ∀ x, Depth u d x → lt x b := by
  let P := fun n => ∃ b, ∀ x, Depth u n x → lt x b
  have dd := depthDef u
  have dp : Definable P := by
    unfold P
    definable
  apply induction_on d dp
  · refine ⟨ordBound u,?_⟩
    intro x hx
    rcases hx.view with ⟨i,k,rfl,p,q⟩|⟨m,_,_,l,_⟩
    · exact smallOrd p q
    · exact (not_lt_zero m l).elim
  intro n ih
  obtain ⟨b,hb⟩ := ih
  refine ⟨add (ordBound u) (bagBound b),?_⟩
  intro x hx
  rcases hx.view with ⟨i,k,rfl,p,q⟩|⟨m,s,rfl,l,_,f⟩
  · exact lt_of_lt_of_le (smallOrd p q) (le_add_right _ _)
  have t : ∀ i, bit s i → lt i b := fun i e =>
    hb _ ((f i e).mono (le_refl u) (lt_succ.mp l))
  exact lt_of_lt_of_le (smallBag t) (le_add_left _ _)

#print axioms wordBound
#print axioms depthBound
end LTF.TOP3.Command.Names
