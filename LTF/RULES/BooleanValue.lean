import LTF.RULES.CodeMap

/-! A definable assignment on Boolean terminals has a uniform arithmetic
valuation. Each internal cutoff has a finite certificate, and overlapping
certificates agree. The predicate on terminals is a parameter, not an
assumed truth predicate for quantified formulas. -/
namespace LTF.RULES.BooleanValue
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {k l c t u : M}

def Terminal (c : M) :=
  (∀ a, c ≠ negCode a) ∧ ∀ a b, c ≠ atom 3 a b

def Table (P : M → Prop) (k t : M) :=
  Free.Laws k t ∧
    ∀ c, lt c k → Terminal c → (bit t c ↔ P c)

theorem terminalDef : Definable (Terminal (M := M)) := by
  unfold Terminal negCode atom pair S
  definable

theorem tableDef (defined : Definable P) : Definable₂ (Table P) := by
  unfold Definable₂ Table
  apply dp_and
  · unfold Free.Laws negCode atom
    repeat' first
      | apply dp_bit
      | apply dt_pair
      | apply dt_var
      | apply dt_const
      | apply dp_eq
      | apply dp_lt
      | apply dp_not
      | apply dp_and
      | apply dp_imp
      | apply dp_iff
      | apply dp_all
  · apply dp_all
    apply dp_imp
    · apply dp_lt <;> apply dt_var
    apply dp_imp
    · apply app₁ terminalDef
      apply dt_var
    apply dp_iff
    · apply dp_bit <;> apply dt_var
    · apply app₁ defined
      apply dt_var

theorem Table.restrict (h : Table P k t) (small : le l k) : Table P l t :=
  ⟨fun c hc => h.1 c (lt_of_lt_of_le hc small),
    fun c hc => h.2 c (lt_of_lt_of_le hc small)⟩

private theorem zeroMark (c e : M) : ¬ mark (num 0 : M) c e :=
  fun h => not_lt_zero _ (Names.bit_lt h)

theorem advance (h : Table P k t) :
    ∃ u, Table P (S k) u ∧ ∀ c, lt c k → (bit t c ↔ bit u c) := by
  have original : Free.Compatible (num 0) (num 0) k (num 0) t :=
    ⟨h.1,fun c _ => ⟨fun hit => (zeroMark c (num 0) hit).elim,
      fun hit => (zeroMark c (num 0) hit).elim⟩⟩
  have choice : ∃ Q : Prop, Free.Legal (num 0) (num 0) k (num 0) t Q ∧
      (Terminal k → (Q ↔ P k)) := by
    by_cases terminal : Terminal k
    · exact ⟨P k,⟨fun a eq => (terminal.1 a eq).elim,
        fun a b eq => (terminal.2 a b eq).elim,
        fun hit => (zeroMark k (num 0) hit).elim,
        fun hit => (zeroMark k (num 0) hit).elim⟩,fun _ => Iff.rfl⟩
    · obtain ⟨Q,legal⟩ := Free.chooseBit
        (fun hit => hit.elim
          (fun h => (zeroMark k (num 0) h).elim)
          (fun h => (zeroMark k (num 0) h).elim))
        (fun h => (zeroMark k (num 0) h).elim) t
      exact ⟨Q,legal,fun yes => (terminal yes).elim⟩
  obtain ⟨Q,legal,terminal⟩ := choice
  obtain ⟨u,full,keep,top⟩ := Free.advance original legal
  refine ⟨u,⟨full.1,?_⟩,keep⟩
  intro c small base
  rcases lt_succ.mp small with low | eq
  · exact (keep c low).symm.trans (h.2 c low base)
  · subst c
    exact top.trans (terminal base)

theorem complete (defined : Definable P) (k : M) : ∃ t, Table P k t := by
  let R := fun k => ∃ t, Table P k t
  have dp : Definable R := by
    unfold Definable R
    apply dp_ex
    apply app₂ (tableDef defined) <;> apply dt_var
  apply induction_on k dp
  · exact ⟨num 0,⟨fun c small => (not_lt_zero c small).elim,
      fun c small => (not_lt_zero c small).elim⟩⟩
  · intro j old
    obtain ⟨t,table⟩ := old
    obtain ⟨u,full,_⟩ := advance table
    exact ⟨u,full⟩

theorem agree (a : Table P k t) (b : Table P l u)
    (left : lt c k) (right : lt c l) : bit t c ↔ bit u c := by
  let R := fun c => lt c k → lt c l → (bit t c ↔ bit u c)
  have dp : Definable R := by
    unfold R bit pair S
    definable
  suffices R c from this left right
  apply strong_induction_on c dp
  intro c ih smallC smallD
  by_cases negative : ∃ x, c = negCode x
  · obtain ⟨x,rfl⟩ := negative
    exact ((a.1 _ smallC x).1 rfl).trans
      ((not_congr (ih x (Choice.negSmall x)
        (lt_trans (Choice.negSmall x) smallC)
        (lt_trans (Choice.negSmall x) smallD))).trans
        ((b.1 _ smallD x).1 rfl).symm)
  by_cases implication : ∃ x y, c = atom 3 x y
  · obtain ⟨x,y,rfl⟩ := implication
    exact ((a.1 _ smallC x).2 y rfl).trans
      ((imp_congr
        (ih x (Choice.leftSmall 3 x y)
          (lt_trans (Choice.leftSmall 3 x y) smallC)
          (lt_trans (Choice.leftSmall 3 x y) smallD))
        (ih y (Choice.rightSmall 3 x y)
          (lt_trans (Choice.rightSmall 3 x y) smallC)
          (lt_trans (Choice.rightSmall 3 x y) smallD))).trans
        ((b.1 _ smallD x).2 y rfl).symm)
  have base : Terminal c :=
    ⟨fun x eq => negative ⟨x,eq⟩,fun x y eq => implication ⟨x,y,eq⟩⟩
  exact (a.2 c smallC base).trans (b.2 c smallD base).symm

def Truth (P : M → Prop) (c : M) :=
  ∃ t, Table P (S c) t ∧ bit t c

theorem truthDef (defined : Definable P) : Definable (Truth P) := by
  unfold Definable Truth
  apply dp_ex
  apply dp_and
  · apply app₂ (tableDef defined)
    · unfold S
      apply dt_add
      · apply dt_var
      · apply dt_const
    · apply dt_var
  · apply dp_bit <;> apply dt_var

theorem Table.read (a : Table P k t) (small : lt c k) : bit t c ↔ Truth P c := by
  constructor
  · intro yes
    exact ⟨t,a.restrict (succ_le_of_lt small),yes⟩
  · rintro ⟨u,b,yes⟩
    exact (agree a b small (lt_succ_self c)).mpr yes

theorem truthNegative (defined : Definable P) (c : M) :
    Truth P (negCode c) ↔ ¬ Truth P c := by
  obtain ⟨t,table⟩ := complete defined (S (negCode c))
  have top := lt_succ_self (negCode c)
  exact (table.read top).symm.trans
    (((table.1 _ top c).1 rfl).trans
      (not_congr (table.read (lt_trans (Choice.negSmall c) top))))

theorem truthImplication (defined : Definable P) (a b : M) :
    Truth P (atom 3 a b) ↔ (Truth P a → Truth P b) := by
  obtain ⟨t,table⟩ := complete defined (S (atom 3 a b))
  have top := lt_succ_self (atom 3 a b)
  exact (table.read top).symm.trans
    (((table.1 _ top a).2 b rfl).trans
      (imp_congr
        (table.read (lt_trans (Choice.leftSmall 3 a b) top))
        (table.read (lt_trans (Choice.rightSmall 3 a b) top))))

theorem truthTerminal (defined : Definable P) (base : Terminal c) :
    Truth P c ↔ P c := by
  obtain ⟨t,table⟩ := complete defined (S c)
  exact (table.read (lt_succ_self c)).symm.trans (table.2 c (lt_succ_self c) base)

theorem leafTerminal (leaf : Free.Leaf c) : Terminal c := by
  obtain ⟨i,j,eq | eq | eq⟩ := leaf <;> subst c
  all_goals
    constructor
    · intro a eq
      have bad := num_inj.mp (pair_inj eq).1
      omega
    · intro a b eq
      have bad := num_inj.mp (pair_inj eq).1
      omega

theorem truthLeaf (defined : Definable P) (leaf : Free.Leaf c) :
    Truth P c ↔ P c :=
  truthTerminal defined (leafTerminal leaf)

#print axioms complete
#print axioms agree
#print axioms truthDef
#print axioms truthNegative
#print axioms truthImplication
#print axioms truthLeaf
end LTF.RULES.BooleanValue
