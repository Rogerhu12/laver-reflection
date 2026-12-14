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
def graph (j : M) := pair (S (mul (num 2) j)) (num 2)
def before (i k j l : M) := lt i j ∨ i = j ∧ lt k l
def predOf (x j l : M) := ∃ i k, x = ord i k ∧ before i k j l

/-- Remove duplicates of ordinals and use the least code of each bit set. -/
def normal (s : M) :=
  (¬ ∃ i k, ∀ x, bit s x ↔ predOf x i k) ∧
  ∀ t, lt t s → ¬ (∀ x, bit t x ↔ bit s x)

def rule (h c y : M) :=
  (∃ i k, y = ord i k ∧ lt i (S (S h))) ∨
  (∃ j, y = boundary j ∧ lt j h) ∨
  (∃ s, y = bag s ∧ normal s ∧ ∀ x, bit s x → bit c x) ∨
  (∃ j, y = graph j ∧ lt (S j) h)

def domain (x h : M) := ∃ c, bit c x ∧ ∀ y, bit c y → rule h c y

/-- The inner sets of an ordered pair always have a finite presentation.
Their exact row can be checked without recursing into graph incidence. -/
def finiteRow (a b z : M) :=
  (∃ k, z = ord (num 0) k ∧ ∀ x, predOf x (num 0) k ↔ x = a ∨ x = b) ∨
  (∃ s, z = bag s ∧ ∀ x, bit s x ↔ x = a ∨ x = b)

def objectPair (a b p : M) :=
  ∃ u v, finiteRow a a u ∧ finiteRow a b v ∧ finiteRow u v p

/-- Shift every ordinal block after the first two. This is a function
on names, with no elementarity assertion. -/
def bare (x y : M) :=
  (∃ i k, x = ord (S (S i)) k ∧ y = ord (S (S (S i))) k) ∨
  (¬ (∃ i k, x = ord (S (S i)) k)) ∧ x = y

/-- Both projections of the certified image are onto the indicated rows. -/
def sends (c s t : M) :=
  (∀ x, bit s x → ∃ y, bit t y ∧ mark c x y) ∧
  (∀ y, bit t y → ∃ x, bit s x ∧ mark c x y)

def action (c x y : M) :=
  ((∃ i k, x = ord i k) ∧ bare x y) ∨
  (∃ j, x = boundary j ∧ y = boundary (S j)) ∨
  (∃ j, x = graph j ∧ y = graph (S j)) ∨
  ∃ s t, x = bag s ∧ y = bag t ∧ normal s ∧ normal t ∧ sends c s t

def GoodLift (c : M) :=
  ∀ x y, mark c x y → (∃ h, domain x h) ∧
    (∀ j, domain x j ↔ domain y (S j)) ∧ action c x y

/-- One internal certificate for all the subnames needed to move x.
The untyped fallback is disjoint from every row of every certificate. -/
def target (x y : M) :=
  (∃ c, GoodLift c ∧ mark c x y) ∨ (¬ ∃ h, domain x h) ∧ x = y

def entry (p j : M) :=
  domain p (S j) ∧ ∃ u v, domain u j ∧ target u v ∧ objectPair u v p

def mem (x y : M) :=
  (∃ i k, y = ord i k ∧ predOf x i k) ∨
  (∃ j, y = boundary j ∧ domain x j) ∨
  (∃ s, y = bag s ∧ bit s x) ∨
  (∃ j, y = graph j ∧ entry x j)

namespace Code
open G.UnitPA (pack)
def alt (p q : Form n) : Form n := .imp (.neg p) q
def ordT (i k : Term n) := pack (.mul (.num 2) i) k
def boundT (j : Term n) := pack (Laver.Arith.next (.mul (.num 2) j)) (.num 0)
def bagT (s : Term n) := pack (Laver.Arith.next (.mul (.num 2) s)) (.num 1)

def graphT (s : Term n) := pack (Laver.Arith.next (.mul (.num 2) s)) (.num 2)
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
    (alt (.ex (.and (.eq y.lift (bagT (.var 0))) (.and (normalF (.var 0))
      (.all (.imp (digit (.var 1) (.var 0)) (digit c.lift.lift (.var 0)))))))
      (.ex (.and (.eq y.lift (graphT (.var 0)))
        (.lt (Laver.Arith.next (.var 0)) h.lift)))))

def domF (x h : Term n) : Form n :=
  .ex (.and (digit (.var 0) x.lift)
    (.all (.imp (digit (.var 1) (.var 0)) (ruleF h.lift.lift (.var 1) (.var 0)))))

def finiteF (a b z : Term n) : Form n :=
  alt (.ex (.and (.eq z.lift (ordT (.num 0) (.var 0)))
    (.all (.iff (predF (.var 0) (.num 0) (.var 1))
      (alt (.eq (.var 0) a.lift.lift) (.eq (.var 0) b.lift.lift))))))
    (.ex (.and (.eq z.lift (bagT (.var 0)))
      (.all (.iff (digit (.var 1) (.var 0))
        (alt (.eq (.var 0) a.lift.lift) (.eq (.var 0) b.lift.lift))))))

def objectF (a b p : Term n) : Form n :=
  .ex (.ex (.and (finiteF a.lift.lift a.lift.lift (.var 1))
    (.and (finiteF a.lift.lift b.lift.lift (.var 0)) (finiteF (.var 1) (.var 0) p.lift.lift))))

def twice (i : Term n) := Laver.Arith.next (Laver.Arith.next i)

def bareF (x y : Term n) : Form n :=
  alt (.ex (.ex (.and (.eq x.lift.lift (ordT (twice (.var 1)) (.var 0)))
    (.eq y.lift.lift (ordT (Laver.Arith.next (twice (.var 1))) (.var 0))))))
    (.and (.neg (.ex (.ex (.eq x.lift.lift (ordT (twice (.var 1)) (.var 0))))))
      (.eq x y))

def markF (c x y : Term n) : Form n := digit c (pack x y)

def sendsF (c s t : Term n) : Form n :=
  .and (.all (.imp (digit s.lift (.var 0))
    (.ex (.and (digit t.lift.lift (.var 0)) (markF c.lift.lift (.var 1) (.var 0))))))
    (.all (.imp (digit t.lift (.var 0))
      (.ex (.and (digit s.lift.lift (.var 0)) (markF c.lift.lift (.var 0) (.var 1))))))

def actionF (c x y : Term n) : Form n :=
  alt (.and (.ex (.ex (.eq x.lift.lift (ordT (.var 1) (.var 0))))) (bareF x y))
    (alt (.ex (.and (.eq x.lift (boundT (.var 0)))
        (.eq y.lift (boundT (Laver.Arith.next (.var 0))))))
      (alt (.ex (.and (.eq x.lift (graphT (.var 0)))
          (.eq y.lift (graphT (Laver.Arith.next (.var 0))))))
        (.ex (.ex (.and (.eq x.lift.lift (bagT (.var 1)))
          (.and (.eq y.lift.lift (bagT (.var 0)))
            (.and (normalF (.var 1)) (.and (normalF (.var 0))
              (sendsF c.lift.lift (.var 1) (.var 0))))))))))

def liftF (c : Term n) : Form n :=
  .all (.all (.imp (markF c.lift.lift (.var 1) (.var 0))
    (.and (.ex (domF (.var 2) (.var 0)))
      (.and (.all (.iff (domF (.var 2) (.var 0))
        (domF (.var 1) (Laver.Arith.next (.var 0)))))
        (actionF c.lift.lift (.var 1) (.var 0))))))

def targetF (x y : Term n) : Form n :=
  alt (.ex (.and (liftF (.var 0)) (markF (.var 0) x.lift y.lift)))
    (.and (.neg (.ex (domF x.lift (.var 0)))) (.eq x y))

def entryF (p j : Term n) : Form n :=
  .and (domF p (Laver.Arith.next j))
    (.ex (.ex (.and (domF (.var 1) j.lift.lift)
      (.and (targetF (.var 1) (.var 0)) (objectF (.var 1) (.var 0) p.lift.lift)))))

def memF (x y : Term n) : Form n :=
  alt (.ex (.ex (.and (.eq y.lift.lift (ordT (.var 1) (.var 0)))
    (predF x.lift.lift (.var 1) (.var 0)))))
  (alt (.ex (.and (.eq y.lift (boundT (.var 0))) (domF x.lift (.var 0))))
    (alt (.ex (.and (.eq y.lift (bagT (.var 0))) (digit (.var 0) x.lift)))
      (.ex (.and (.eq y.lift (graphT (.var 0))) (entryF x.lift (.var 0))))))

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
    bagT,graphT,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_dom (x h : Term n) : sat ρ (domF x h) ↔ domain (val ρ x) (val ρ h) := by
  simp only [domF,sat_ex,sat_and,sat_digit,sat_rule,sat,val,val_lift]
  <;> rfl

theorem sat_finite (a b z : Term n) :
    sat ρ (finiteF a b z) ↔ finiteRow (val ρ a) (val ρ b) (val ρ z) := by
  simp only [finiteF,sat_ex,sat_alt,sat_and,sat_iff,sat_pred,sat_digit,sat,ordT,
    bagT,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_object (a b p : Term n) :
    sat ρ (objectF a b p) ↔ objectPair (val ρ a) (val ρ b) (val ρ p) := by
  simp only [objectF,sat_ex,sat_and,sat_finite,val_lift]
  <;> rfl

theorem sat_bare (x y : Term n) :
    sat ρ (bareF x y) ↔ bare (val ρ x) (val ρ y) := by
  simp only [bareF,sat_alt,sat_ex,sat_and,sat,ordT,twice,G.UnitPA.pack,
    Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_markF (c x y : Term n) :
    sat ρ (markF c x y) ↔ mark (val ρ c) (val ρ x) (val ρ y) := by
  rw [markF,sat_digit]
  <;> rfl

theorem sat_sendsF (c s t : Term n) :
    sat ρ (sendsF c s t) ↔ sends (val ρ c) (val ρ s) (val ρ t) := by
  simp only [sendsF,sat_and,sat_ex,sat_markF,sat_digit,sat,val_lift,val]
  <;> rfl

theorem sat_actionF (c x y : Term n) :
    sat ρ (actionF c x y) ↔ action (val ρ c) (val ρ x) (val ρ y) := by
  simp only [actionF,sat_alt,sat_ex,sat_and,sat_normal,sat_bare,sat_sendsF,sat,
    boundT,graphT,bagT,ordT,G.UnitPA.pack,Laver.Arith.next,val_lift,val]
  <;> rfl

theorem sat_liftF (c : Term n) : sat ρ (liftF c) ↔ GoodLift (val ρ c) := by
  simp only [liftF,sat_markF,sat_and,sat_ex,sat_iff,sat_dom,sat_actionF,sat,
    Laver.Arith.next,val_lift,val]
  <;> rfl

theorem sat_target (x y : Term n) :
    sat ρ (targetF x y) ↔ target (val ρ x) (val ρ y) := by
  simp only [targetF,sat_alt,sat_ex,sat_and,sat_dom,sat_markF,sat_liftF,sat,val_lift,val]
  <;> rfl

theorem sat_entry (p j : Term n) :
    sat ρ (entryF p j) ↔ entry (val ρ p) (val ρ j) := by
  simp only [entryF,sat_ex,sat_and,sat_dom,sat_target,sat_object,Laver.Arith.next,val,val_lift]
  <;> rfl

theorem sat_mem (x y : Term n) : sat ρ (memF x y) ↔ mem (val ρ x) (val ρ y) := by
  simp only [memF,sat_entry,sat_alt,sat_ex,sat_and,sat_pred,sat_dom,sat_digit,sat,
    ordT,boundT,bagT,graphT,G.UnitPA.pack,Laver.Arith.next,val,val_lift]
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

theorem graph_inj (e : graph i = graph j) : i = j :=
  mul_left_cancel zero_lt_two (succ_inj (pair_inj e).1)

theorem graph_ne_ord : graph i ≠ ord j l :=
  fun e => oddEven i j (pair_inj e).1

theorem graph_ne_bound : graph i ≠ boundary j := by
  intro e
  have q : (num 2 : M) = num 0 := (pair_inj e).2
  rw [numeral 1] at q
  exact succ_ne_zero _ q

theorem graph_ne_bag : graph i ≠ bag j := by
  intro e
  have q : (num 2 : M) = num 1 := (pair_inj e).2
  rw [numeral 1,numeral 0] at q
  exact succ_ne_zero _ (succ_inj q)

theorem mem_ord : mem x (ord i k) ↔ predOf x i k := by
  constructor
  · rintro (⟨j,l,e,hp⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩)
    · obtain ⟨rfl,rfl⟩ := ord_inj e
      exact hp
    · exact (bound_ne_ord e.symm).elim
    · exact (bag_ne_ord e.symm).elim
    · exact (graph_ne_ord e.symm).elim
  · exact fun p => .inl ⟨i,k,rfl,p⟩

theorem mem_bound : mem x (boundary j) ↔ domain x j := by
  constructor
  · rintro (⟨_,_,e,_⟩|⟨i,e,p⟩|⟨_,e,_⟩|⟨_,e,_⟩)
    · exact (bound_ne_ord e).elim
    · obtain rfl := boundary_inj e
      exact p
    · exact (bound_ne_bag e).elim
    · exact (graph_ne_bound e.symm).elim
  · exact fun p => .inr (.inl ⟨j,rfl,p⟩)

theorem mem_bag : mem x (bag s) ↔ bit s x := by
  constructor
  · rintro (⟨_,_,e,_⟩|⟨_,e,_⟩|⟨i,e,p⟩|⟨_,e,_⟩)
    · exact (bag_ne_ord e).elim
    · exact (bound_ne_bag e.symm).elim
    · obtain rfl := bag_inj e
      exact p
    · exact (graph_ne_bag e.symm).elim
  · exact fun p => .inr (.inr (.inl ⟨s,rfl,p⟩))

theorem mem_graph : mem x (graph j) ↔ entry x j := by
  constructor
  · rintro (⟨_,_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨i,e,p⟩)
    · exact (graph_ne_ord e).elim
    · exact (graph_ne_bound e).elim
    · exact (graph_ne_bag e).elim
    · obtain rfl := graph_inj e
      exact p
  · exact fun p => .inr (.inr (.inr ⟨j,rfl,p⟩))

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
