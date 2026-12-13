import LTF.H6.NormUnique
import LTF.H6.Replacement

/-! Simultaneous traversal of a formula and a variable replacement.
A traversal is allowed to keep a whole subtree unchanged. For a
nontrivial replacement under a universal, the common binder must be
distinct from both free names. There is no bound on quantifier depth. -/
namespace LTF.H6.Norm
open Laver.Arith
open LTF.A.Model
open Diagonal (atom)
open Choice (atomT bitF sat_bitF val_atom)
open Aliases (Allowed Same First)
open Names.Code (alt sat_alt)
variable {M : Type} [Ops M] {n : Nat}

def Under (t x y c q : M) :=
  ∃ i j k, c = atom 4 i j ∧ q = atom 4 i k ∧ x ≠ i ∧ y ≠ i ∧ mark t j k

def Paired (x y a d : M) :=
  ∃ t, mark t a d ∧ ∀ c q, mark t c q → c = q ∨ Replacement.step t x y c q ∨ Under t x y c q

def underF (t x y c q : Term n) : Form n :=
  .ex (.ex (.ex (
    .and (.eq c.lift.lift.lift (atomT 4 (.var 2) (.var 1)))
    (.and (.eq q.lift.lift.lift (atomT 4 (.var 2) (.var 0)))
    (.and (.neg (.eq x.lift.lift.lift (.var 2)))
    (.and (.neg (.eq y.lift.lift.lift (.var 2)))
      (bitF t.lift.lift.lift (.var 1) (.var 0))))))))

def checkF (t x y c q : Term n) :=
  alt (.eq c q) (alt (Replacement.stepF t x y c q) (underF t x y c q))

def pairedF (x y a d : Term n) : Form n :=
  .ex (.and (bitF (.var 0) a.lift d.lift)
    (.all (.all (.imp (bitF (.var 2) (.var 1) (.var 0))
      (checkF (.var 2) x.lift.lift.lift y.lift.lift.lift (.var 1) (.var 0))))))

variable [IsPA M] {u v e a d c q x y i j k l : M}

theorem sat_paired (ρ : Fin n → M) (x y a d : Term n) :
    sat ρ (pairedF x y a d) ↔ Paired (val ρ x) (val ρ y) (val ρ a) (val ρ d) := by
  simp only [pairedF,checkF,underF,sat_ex,sat_alt,sat_and,sat,sat_bitF,
    Replacement.sat_step,val_lift,val_atom]
  <;> rfl

private theorem index (g : Same e x y) (h : EqualScope u v)
    (l₁ : ¬ bit u x) (l₂ : ¬ bit u y) (r : Replacement.changeIndex x y i j)
    (f : First u e i k) (p : First v e j l) : k = l := by
  have ok : Allowed u e i j := by
    rcases r with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · exact .inr ⟨l₁,l₂,g⟩
    · exact .inl rfl
  exact Aliases.coincide ok f (h.move p)

/-- At a common assignment, equality of the two variable values makes
the *entire* normalized codes equal, including the quantified leaves
which supply free bits to the completion. -/
theorem congruent (tr : Paired x y c q) (g : Same e x y)
    (h : EqualScope u v) (l₁ : ¬ bit u x) (l₂ : ¬ bit u y)
    (f : Graph u e c a) (p : Graph v e q d) : a = d := by
  obtain ⟨t,root,step⟩ := tr
  let R := fun z => ∀ w u v a d, mark t z w → EqualScope u v → ¬ bit u x → ¬ bit u y →
    Graph u e z a → Graph v e w d → a = d
  have dp : Definable R := by
    unfold Definable R EqualScope
    repeat' first
      | apply app₄ defGraph
      | apply dp_bit
      | apply dp_mark
      | apply dt_pair
      | apply dt_const
      | apply dt_var
      | apply dp_not
      | apply dp_imp
      | apply dp_eq
      | apply dp_iff
      | apply dp_all
  suffices R c from this _ _ _ _ _ root h l₁ l₂ f p
  apply strong_induction_on c dp
  intro z ih w u v a d h₀ eq hx hy m n
  rcases step z w h₀ with rfl|⟨i,j,k,l,⟨r,s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|
      ⟨rfl,rfl,b⟩|⟨rfl,rfl,b,t'⟩⟩|⟨i,j,k,rfl,rfl,xi,yi,b⟩
  · exact uniform eq m n
  · obtain ⟨_,_,rfl,r₁,s₁⟩ := m.eq
    obtain ⟨_,_,rfl,r₂,s₂⟩ := n.eq
    rw [index g eq hx hy r r₁ r₂,index g eq hx hy s s₁ s₂]
  · obtain ⟨_,_,rfl,r₁,s₁⟩ := m.mem
    obtain ⟨_,_,rfl,r₂,s₂⟩ := n.mem
    rw [index g eq hx hy r r₁ r₂,index g eq hx hy s s₁ s₂]
  · obtain ⟨_,rfl,r₁⟩ := m.neg
    obtain ⟨_,rfl,r₂⟩ := n.neg
    rw [ih i (Choice.negSmall i) _ _ _ _ _ b eq hx hy r₁ r₂]
  · obtain ⟨_,_,rfl,r₁,s₁⟩ := m.imp
    obtain ⟨_,_,rfl,r₂,s₂⟩ := n.imp
    rw [ih i (Choice.leftSmall _ _ _) _ _ _ _ _ b eq hx hy r₁ r₂,
      ih j (Choice.rightSmall _ _ _) _ _ _ _ _ t' eq hx hy s₁ s₂]
  · obtain ⟨u',_,rfl,r₁,s₁⟩ := m.all
    obtain ⟨v',_,rfl,r₂,s₂⟩ := n.all
    have ax : ¬ bit u' x := fun z => ((r₁ x).mp z).elim hx xi
    have ay : ¬ bit u' y := fun z => ((r₁ y).mp z).elim hy yi
    rw [ih j (Choice.rightSmall _ _ _) _ _ _ _ _ b (eq.more r₁ r₂) ax ay s₁ s₂]

theorem coincide (tr : Paired x y c q) (g : Same e x y)
    (f : Graph (num 0) e c a) (p : Graph (num 0) e q d) : a = d :=
  congruent tr g (fun _ => Iff.rfl) (fun k => not_lt_zero _ (Names.bit_lt k))
    (fun k => not_lt_zero _ (Names.bit_lt k)) f p

#print axioms coincide
end LTF.H6.Norm
