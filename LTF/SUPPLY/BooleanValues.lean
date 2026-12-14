import LTF.SUPPLY.Boolean

/-! Construct one Boolean value table for a prescribed internal leaf table.
Its domain can have nonstandard size. -/
namespace LTF.SUPPLY.Boolean
open Laver.Arith LTF.A.Model
open LTF.H6.Free
open LTF.H6.Diagonal (atom)
open LTF.H6.Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]

def Valuation (q n t : M) : Prop :=
  Laws n t ∧ ∀ c, lt c n → Leaf c → (bit t c ↔ bit q c)

theorem valuation (q n : M) : ∃ t, Valuation q n t := by
  let R := fun k : M => ∃ t, Compatible (num 0) (num 0) k (num 0) t ∧
    ∀ c, lt c k → Leaf c → (bit t c ↔ bit q c)
  have dp : Definable R := by
    unfold Definable R Compatible Laws Leaf negCode atom
    repeat' first
      | apply dp_mark | apply dp_bit | apply dt_pair | apply dt_var | apply dt_const
      | apply dp_eq | apply dp_lt | apply dp_not | apply dp_and | apply dp_or
      | apply dp_imp | apply dp_iff | apply dp_all | apply dp_ex
  have zeroMark (c : M) : ¬ mark (num 0) c (num 0) :=
    fun h => not_lt_zero _ (H6.Names.bit_lt h)
  have all : R n := by
    apply induction_on n dp
    · refine ⟨num 0,⟨?_,?_⟩,?_⟩
      · exact fun c hc => (not_lt_zero c hc).elim
      · exact fun c hc => (not_lt_zero c hc).elim
      · exact fun c hc => (not_lt_zero c hc).elim
    · intro k ih
      obtain ⟨t,comp,old⟩ := ih
      have step : ∃ P, Legal (num 0) (num 0) k (num 0) t P ∧
          (Leaf k → (P ↔ bit q k)) := by
        by_cases leaf : Leaf k
        · exact ⟨bit q k,leafLegal leaf
            (fun h => (zeroMark k h).elim) (fun h => (zeroMark k h).elim),
            fun _ => Iff.rfl⟩
        · obtain ⟨P,ok⟩ := chooseBit
            (fun h => (h.elim (zeroMark k) (zeroMark k)).elim)
            (fun h => (zeroMark k h).elim) t
          exact ⟨P,ok,fun h => (leaf h).elim⟩
      obtain ⟨P,law,value⟩ := step
      obtain ⟨u,ok,keep,last⟩ := advance comp law
      refine ⟨u,ok,?_⟩
      intro c hc leaf
      rcases lt_succ.mp hc with small | eq
      · exact (keep c small).symm.trans (old c small leaf)
      · subst c
        exact last.trans (value leaf)
  obtain ⟨t,ok,read⟩ := all
  exact ⟨t,ok.1,read⟩

theorem intervalSupport (n : M) : ∃ r, ∀ c, bit r c ↔ lt c n := by
  obtain ⟨r,hr,_⟩ := H6.Names.code_of
    (P := fun c => lt c n) (by definable) n (fun _ h => h)
  exact ⟨r,hr⟩

theorem closedInterval {r n : M} (range : ∀ c, bit r c ↔ lt c n) :
    ClosedSupport r := by
  intro c hc a
  have cn := (range c).mp hc
  constructor
  · intro eq
    apply (range a).mpr
    have small := H6.Choice.negSmall a
    rw [← eq] at small
    exact lt_trans small cn
  · intro d eq
    constructor
    · apply (range a).mpr
      have small := H6.Choice.leftSmall 3 a d
      rw [← eq] at small
      exact lt_trans small cn
    · apply (range d).mpr
      have small := H6.Choice.rightSmall 3 a d
      rw [← eq] at small
      exact lt_trans small cn

theorem valuesInterval {r n t : M} (range : ∀ c, bit r c ↔ lt c n)
    (law : Laws n t) : Values r t :=
  fun c hc => law c ((range c).mp hc)

theorem reflectValuation (w : Form 4) (h q n t c e : M)
    (values : Valuation q n t) (inside : lt c n)
    (yes : ∀ a, lt a n → Leaf a →
      Positive (H6.Tower.names h) (H6.Choice.chart w) a e → bit q a)
    (no : ∀ a, lt a n → Leaf a →
      Negative (H6.Tower.names h) (H6.Choice.chart w) a e → ¬ bit q a) :
    (Positive (H6.Tower.names h) (H6.Choice.chart w) c e → bit t c) ∧
    (Negative (H6.Tower.names h) (H6.Choice.chart w) c e → ¬ bit t c) := by
  obtain ⟨r,range⟩ := intervalSupport n
  apply reflect w h r t c e ((range c).mpr inside)
    (closedInterval range) (valuesInterval range values.1)
  · intro a hit leaf pos
    have low := (range a).mp hit
    exact (values.2 a low leaf).mpr (yes a low leaf pos)
  · intro a hit leaf neg truth
    have low := (range a).mp hit
    exact no a low leaf neg ((values.2 a low leaf).mp truth)

#print axioms valuation
#print axioms reflectValuation
end LTF.SUPPLY.Boolean
