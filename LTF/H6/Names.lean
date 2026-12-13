import LTF.Endpoint.Fixed
import LTF.A.Comprehension
import LTF.A.DefTerm
import LTF.L1.Top

/-!
A graded family of sets, interpreted uniformly in every PA model.
The ordinal labels use lexicographic order.  Column zero has exactly
the original beta codes.  A boundary at j contains the entire j-th
domain.  The other constructor admits arbitrary internally finite
sets, including sets with no occurrence of beta(0).

A certificate is a bit set of subexpressions, *not* a finite list of
the members of an infinite ordinal or boundary.  Thus neither of the
two infinite constructors consumes a binder budget.
-/
namespace LTF.H6.Names
open Laver.Arith LTF.A.Model
variable {M : Type} [Ops M] {n : Nat}

def ord (i k : M) := pair (mul (num 2) i) k
def boundary (j : M) := pair (S (mul (num 2) j)) (num 0)
def bag (s : M) := pair (S (mul (num 2) s)) (num 1)
def before (i k j l : M) := lt i j ∨ i = j ∧ lt k l
def predOf (x j l : M) := ∃ i k, x = ord i k ∧ before i k j l

/-- Remove duplicates of ordinals and use the least code of each bit set. -/
def normal (s : M) :=
  (¬ ∃ i k, ∀ x, bit s x ↔ predOf x i k) ∧
  ∀ t, lt t s → ¬ (∀ x, bit t x ↔ bit s x)

def rule (h c y : M) :=
  (∃ i k, y = ord i k ∧ lt i (S (S h))) ∨
  (∃ j, y = boundary j ∧ lt j h) ∨
  (∃ s, y = bag s ∧ normal s ∧ ∀ x, bit s x → bit c x)

def domain (x h : M) := ∃ c, bit c x ∧ ∀ y, bit c y → rule h c y

def mem (x y : M) :=
  (∃ i k, y = ord i k ∧ predOf x i k) ∨
  (∃ j, y = boundary j ∧ domain x j) ∨
  (∃ s, y = bag s ∧ bit s x)

namespace Code
open G.UnitPA (pack)
def alt (p q : Form n) : Form n := .imp (.neg p) q
def ordT (i k : Term n) := pack (.mul (.num 2) i) k
def boundT (j : Term n) := pack (Laver.Arith.next (.mul (.num 2) j)) (.num 0)
def bagT (s : Term n) := pack (Laver.Arith.next (.mul (.num 2) s)) (.num 1)

def digit (s i : Term n) : Form n :=
  .ex (.and (.lt (.var 0) (Laver.Arith.next s.lift))
    (.ex (.and (.lt (.var 0) (.pow (.num 2) i.lift.lift))
      (.eq s.lift.lift (.add (pack i.lift.lift (.var 1)) (.var 0))))))

def predF (x j l : Term n) : Form n :=
  .ex (.ex (.and (.eq x.lift.lift (ordT (.var 1) (.var 0)))
    (alt (.lt (.var 1) j.lift.lift)
      (.and (.eq (.var 1) j.lift.lift) (.lt (.var 0) l.lift.lift)))))

def normalF (s : Term n) : Form n :=
  .and (.neg (.ex (.ex (.all (.iff (digit s.lift.lift.lift (.var 0))
    (predF (.var 0) (.var 2) (.var 1)))))))
    (.all (.imp (.lt (.var 0) s.lift)
      (.neg (.all (.iff (digit (.var 1) (.var 0)) (digit s.lift.lift (.var 0)))))))

def ruleF (h c y : Term n) : Form n :=
  alt (.ex (.ex (.and (.eq y.lift.lift (ordT (.var 1) (.var 0)))
    (.lt (.var 1) (Laver.Arith.next (Laver.Arith.next h.lift.lift))))))
  (alt (.ex (.and (.eq y.lift (boundT (.var 0))) (.lt (.var 0) h.lift)))
    (.ex (.and (.eq y.lift (bagT (.var 0))) (.and (normalF (.var 0))
      (.all (.imp (digit (.var 1) (.var 0)) (digit c.lift.lift (.var 0))))))))

def domF (x h : Term n) : Form n :=
  .ex (.and (digit (.var 0) x.lift)
    (.all (.imp (digit (.var 1) (.var 0)) (ruleF h.lift.lift (.var 1) (.var 0)))))

def memF (x y : Term n) : Form n :=
  alt (.ex (.ex (.and (.eq y.lift.lift (ordT (.var 1) (.var 0)))
    (predF x.lift.lift (.var 1) (.var 0)))))
  (alt (.ex (.and (.eq y.lift (boundT (.var 0))) (domF x.lift (.var 0))))
    (.ex (.and (.eq y.lift (bagT (.var 0))) (digit (.var 0) x.lift))))

variable (ρ : Fin n → M)

theorem sat_alt (p q : Form n) : sat ρ (alt p q) ↔ sat ρ p ∨ sat ρ q := by
  rw [alt,sat,sat,← Classical.or_iff_not_imp_left]

theorem sat_digit (s i : Term n) : sat ρ (digit s i) ↔ bit (val ρ s) (val ρ i) := by
  simp only [digit,sat_ex,sat_and,sat,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_pred (x j l : Term n) :
    sat ρ (predF x j l) ↔ predOf (val ρ x) (val ρ j) (val ρ l) := by
  simp only [predF,sat_ex,sat_and,sat_alt,sat,ordT,G.UnitPA.pack,val,val_lift]
  <;> rfl

theorem sat_normal (s : Term n) : sat ρ (normalF s) ↔ normal (val ρ s) := by
  simp only [normalF,sat_and,sat_ex,sat_iff,sat_digit,sat_pred,sat,val,val_lift]
  <;> rfl

theorem sat_rule (h c y : Term n) :
    sat ρ (ruleF h c y) ↔ rule (val ρ h) (val ρ c) (val ρ y) := by
  simp only [ruleF,sat_alt,sat_ex,sat_and,sat_normal,sat_digit,sat,ordT,boundT,
    bagT,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_dom (x h : Term n) : sat ρ (domF x h) ↔ domain (val ρ x) (val ρ h) := by
  simp only [domF,sat_ex,sat_and,sat_digit,sat_rule,sat,val,val_lift]
  <;> rfl

theorem sat_mem (x y : Term n) : sat ρ (memF x y) ↔ mem (val ρ x) (val ρ y) := by
  simp only [memF,sat_alt,sat_ex,sat_and,sat_pred,sat_dom,sat_digit,sat,
    ordT,boundT,bagT,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
  <;> rfl
end Code

variable [IsPA M] {x y i k j l h s : M}

theorem ord_inj (e : ord i k = ord j l) : i = j ∧ k = l :=
  ⟨mul_left_cancel zero_lt_two (pair_inj e).1,(pair_inj e).2⟩

theorem boundary_inj (e : boundary i = boundary j) : i = j :=
  mul_left_cancel zero_lt_two (succ_inj (pair_inj e).1)

theorem bag_inj (e : bag i = bag j) : i = j :=
  mul_left_cancel zero_lt_two (succ_inj (pair_inj e).1)

theorem bound_ne_ord : boundary i ≠ ord j l :=
  fun e => oddEven i j (pair_inj e).1

theorem bag_ne_ord : bag i ≠ ord j l :=
  fun e => oddEven i j (pair_inj e).1

theorem bound_ne_bag : boundary i ≠ bag j := by
  intro e
  exact lt_irrefl _ ((pair_inj e).2 ▸ (zero_lt_one (M := M)) : lt (num 1) (num 1))

theorem mem_ord : mem x (ord i k) ↔ predOf x i k := by
  constructor
  · rintro (⟨j,l,e,hp⟩|⟨_,e,_⟩|⟨_,e,_⟩)
    · obtain ⟨rfl,rfl⟩ := ord_inj e
      exact hp
    · exact (bound_ne_ord e.symm).elim
    · exact (bag_ne_ord e.symm).elim
  · exact fun p => .inl ⟨i,k,rfl,p⟩

theorem mem_bound : mem x (boundary j) ↔ domain x j := by
  constructor
  · rintro (⟨_,_,e,_⟩|⟨i,e,p⟩|⟨_,e,_⟩)
    · exact (bound_ne_ord e).elim
    · obtain rfl := boundary_inj e
      exact p
    · exact (bound_ne_bag e).elim
  · exact fun p => .inr (.inl ⟨j,rfl,p⟩)

theorem mem_bag : mem x (bag s) ↔ bit s x := by
  constructor
  · rintro (⟨_,_,e,_⟩|⟨_,e,_⟩|⟨i,e,p⟩)
    · exact (bag_ne_ord e).elim
    · exact (bound_ne_bag e.symm).elim
    · obtain rfl := bag_inj e
      exact p
  · exact fun p => .inr (.inr ⟨s,rfl,p⟩)

theorem comparable : mem (ord i k) (ord j l) ↔ before i k j l := by
  rw [mem_ord]
  constructor
  · rintro ⟨a,b,e,p⟩
    obtain ⟨rfl,rfl⟩ := ord_inj e
    exact p
  · exact fun p => ⟨i,k,rfl,p⟩

theorem numeral_label (k : M) : ord (num 0) k = pair (num 0) k := by
  rw [ord,mul_zero]

theorem strict (j : M) : mem (boundary j) (boundary (S j)) := by
  rw [mem_bound]
  obtain ⟨c,hc,hbit⟩ := comprehension (P := fun z => z = boundary j)
    (by definable) (S (boundary j))
  have seen : ∀ y, bit c y → y = boundary j := by
    intro y hy
    by_cases small : lt y (S (boundary j))
    · exact (hbit y small).mp hy
    obtain ⟨q,_,r,_,e⟩ := hy
    have large := le_trans (pow_le_pow_two (le_of_not_lt small))
      (le_trans (le_mul_of_pos_right (pow (num 2) y) (zero_lt_succ (mul (num 2) q)))
        (le_add_right (pair y q) r))
    rw [← e] at large
    exact (not_lt_of_le large hc).elim
  exact ⟨c,(hbit _ (lt_succ_self _)).mpr rfl,fun _ e =>
    .inr (.inl ⟨j,seen _ e,lt_succ_self _⟩)⟩

end LTF.H6.Names
