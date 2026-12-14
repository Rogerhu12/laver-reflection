import LTF.RULES.BinderRules

/-! Finite prefixes for the fixed-binder filter agree and extend.
Only their finite code intervals are compared. No table of all
assignments and no simultaneous all-binder satisfaction is asserted. -/
namespace LTF.RULES.BinderPrefix
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open BinderEval
open BinderFilter (Table AllBody)
open DistFresh (Except)
variable {M : Type} [Ops M] [IsPA M]
variable {h i e f c k l t u : M}

theorem restrict (table : Table h i e k t) (small : le l k) : Table h i e l t :=
  ⟨fun c low => table.1 c (lt_of_lt_of_le low small),
    fun c low => table.2.1 c (lt_of_lt_of_le low small),
    fun a low => table.2.2.1 a (lt_of_lt_of_le low small),
    fun c f low => table.2.2.2 c f (lt_of_lt_of_le low small)⟩

theorem evalOwnKept (low : lt c k)
    (keep : ∀ d, lt d k → Own i d → (bit t d ↔ bit u d)) :
    Eval h i t e c ↔ Eval h i u e c := by
  apply truthCongruent
  intro d small _
  have below : lt d k := lt_of_le_of_lt (lt_succ.mp small) low
  by_cases own : Own i d
  · simpa [TerminalReading,own] using keep d below own
  · simp [TerminalReading,own]

theorem ownAgree (left : Table h i e k t) (right : Table h i f l u)
    (same : Except i e f) (own : Own i c) (lowLeft : lt c k) (lowRight : lt c l) :
    bit t c ↔ bit u c := by
  let R := fun c => Own i c → lt c k → lt c l → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold Definable R
    repeat' first
      | apply app₂ ownDefined
      | apply dp_bit
      | apply dt_const
      | apply dt_var
      | apply dp_lt
      | apply dp_imp
      | apply dp_iff
  suffices R c from this own lowLeft lowRight
  apply strong_induction_on c dp
  intro c ih own lowLeft lowRight
  obtain ⟨a,rfl⟩ := own
  have keep (d : M) (low : lt d (atom 4 i a)) (own : Own i d) :
      bit t d ↔ bit u d :=
    ih d low own (lt_trans low lowLeft) (lt_trans low lowRight)
  have bodies : AllBody h i e t a ↔ AllBody h i f u a := by
    constructor
    · intro every g related admitted
      have moved : Except i e g := fun j ne z => (same j ne z).trans (related j ne z)
      exact (evalOwnKept (Choice.rightSmall 4 i a) keep).mp (every g moved admitted)
    · intro every g related admitted
      have moved : Except i f g := fun j ne z => (same j ne z).symm.trans (related j ne z)
      exact (evalOwnKept (Choice.rightSmall 4 i a) keep).mpr (every g moved admitted)
  exact (left.2.2.1 a lowLeft).trans (bodies.trans (right.2.2.1 a lowRight).symm)

theorem agree (left : Table h i e k t) (right : Table h i e l u)
    (lowLeft : lt c k) (lowRight : lt c l) : bit t c ↔ bit u c := by
  let R := fun c => lt c k → lt c l → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold R bit pair S
    definable
  suffices R c from this lowLeft lowRight
  apply strong_induction_on c dp
  intro c ih lowLeft lowRight
  by_cases own : Own i c
  · exact ownAgree left right (exceptRefl i e) own lowLeft lowRight
  by_cases negative : ∃ a, c = negCode a
  · obtain ⟨a,rfl⟩ := negative
    have child := ih a (Choice.negSmall a)
      (lt_trans (Choice.negSmall a) lowLeft) (lt_trans (Choice.negSmall a) lowRight)
    exact ((left.1 _ lowLeft a).1 rfl).trans
      ((not_congr child).trans ((right.1 _ lowRight a).1 rfl).symm)
  by_cases implication : ∃ a b, c = atom 3 a b
  · obtain ⟨a,b,rfl⟩ := implication
    have first := ih a (Choice.leftSmall 3 a b)
      (lt_trans (Choice.leftSmall 3 a b) lowLeft) (lt_trans (Choice.leftSmall 3 a b) lowRight)
    have second := ih b (Choice.rightSmall 3 a b)
      (lt_trans (Choice.rightSmall 3 a b) lowLeft) (lt_trans (Choice.rightSmall 3 a b) lowRight)
    exact ((left.1 _ lowLeft a).2 b rfl).trans
      ((imp_congr first second).trans ((right.1 _ lowRight a).2 b rfl).symm)
  have terminal : BooleanValue.Terminal c :=
    ⟨fun a eq => negative ⟨a,eq⟩,fun a b eq => implication ⟨a,b,eq⟩⟩
  exact (left.2.1 c lowLeft terminal own).trans (right.2.1 c lowRight terminal own).symm

theorem extend (old : Table h i e k t) (cut : M) (room : le k cut) :
    ∃ u, Table h i e cut u ∧ ∀ c, lt c k → (bit t c ↔ bit u c) := by
  obtain ⟨u,newTable⟩ := BinderFilter.complete h i e cut
  exact ⟨u,newTable,fun c low => agree old newTable low (lt_of_lt_of_le low room)⟩

theorem freshAgreement (left : Table h i e k t) (right : Table h i f l u)
    (same : Except i e f) (wf : LTF.LA2.Checker.WF c)
    (absent : LTF.LA2.Checker.Absent i c) (lowLeft : lt c k) (lowRight : lt c l) :
    bit t c ↔ bit u c := by
  have keep (d : M) (low : lt d (S c)) (own : Own i d) :
      bit t d ↔ bit u d :=
    ownAgree left right same own
      (lt_of_le_of_lt (lt_succ.mp low) lowLeft)
      (lt_of_le_of_lt (lt_succ.mp low) lowRight)
  exact (left.read lowLeft).trans
    ((BinderDistribution.fresh wf absent same).trans
      ((evalOwnKept (lt_succ_self c) keep).trans (right.read lowRight).symm))

#print axioms ownAgree
#print axioms agree
#print axioms extend
#print axioms freshAgreement
end LTF.RULES.BinderPrefix
