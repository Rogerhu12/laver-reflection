import LTF.RULES.RankTailBudget
import LTF.RULES.RankTailDef

/-! Internally long decreasing-rank query windows.
The whole finite assignment is selected before any mask response.
Window n is the original cutoff; each lower index contains the next
expansion. The sequence length ranges over the PA model. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {R : M → M → Prop}
variable {n start plan i j upper lower : M}

def Plan (R : M → M → Prop) (n start plan : M) :=
  Lookup plan n start ∧
    ∀ q u v, lt q n → Lookup plan (S q) u → Lookup plan q v →
      le u v ∧ R u v

private theorem away {old fresh indexCode value q x : M}
    (change : Assignment.Change old indexCode value fresh) (different : q ≠ indexCode)
    (read : Lookup fresh q x) : Lookup old q x := by
  obtain ⟨y,seen⟩ := Diagonal.existsLookup old q
  have equal : y = x := Diagonal.unique (change.2 q different y seen) read
  exact equal ▸ seen

private theorem beforeSucc {q n : M} (small : le q n) : q ≠ S n := by
  intro equal
  subst q
  exact not_lt_of_le small (lt_succ_self n)

theorem existsPlan (defined : Definable₂ R)
    (expand : ∀ x, ∃ y, le x y ∧ R x y) (n start : M) :
    ∃ plan, Plan R n start plan := by
  have dp : Definable (fun n : M => ∀ start, ∃ plan, Plan R n start plan) := by
    unfold Definable Plan le S
    repeat' first
      | apply app₂ defined
      | apply Assignment.dpLookup
      | apply dt_add
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_eq
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  suffices ∀ initial, ∃ plan, Plan R n initial plan from this start
  apply induction_on n dp
  · intro initial
    refine ⟨pair initial (num 0),Assignment.first initial (num 0),?_⟩
    intro q u v small
    exact (not_lt_zero q small).elim
  · intro n previous initial
    obtain ⟨expanded,grows,covered⟩ := expand initial
    obtain ⟨old,atTop,steps⟩ := previous expanded
    obtain ⟨fresh,change⟩ := Assignment.replaceName (S n) initial old
    refine ⟨fresh,change.1,?_⟩
    intro q u v small high low
    rcases lt_succ.mp small with before | equal
    · have atQ : q ≠ S n := beforeSucc (.inl before)
      have atNext : S q ≠ S n :=
        fun same => lt_irrefl n (succ_inj same ▸ before)
      exact steps q u v before (away change atNext high) (away change atQ low)
    · subst q
      have upperEq : u = initial := Diagonal.unique high change.1
      have retained : Lookup fresh n expanded :=
        change.2 n (beforeSucc (.inr rfl)) expanded atTop
      have lowerEq : v = expanded := Diagonal.unique low retained
      rw [upperEq,lowerEq]
      exact ⟨grows,covered⟩

/-- All comparisons concern actual internal lookups, not an
external list or an iteration over standard natural numbers. -/
theorem Plan.monotone (built : Plan R n start plan)
    (ordered : le i j) (within : le j n)
    (high : Lookup plan j upper) (low : Lookup plan i lower) : le upper lower := by
  let P := fun j : M => ∀ i u v, le i j → le j n →
    Lookup plan j u → Lookup plan i v → le u v
  have dp : Definable P := by
    unfold Definable P le
    repeat' first
      | apply Assignment.dpLookup
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_eq
      | apply dp_or
      | apply dp_imp
      | apply dp_all
  suffices P j from this i upper lower ordered within high low
  apply induction_on j dp
  · intro i u v small _ atZero atI
    rcases small with impossible | equal
    · exact (not_lt_zero i impossible).elim
    · subst i
      exact .inr (Diagonal.unique atZero atI)
  · intro j previous i u v small inside atNext atI
    by_cases same : i = S j
    · subst i
      exact .inr (Diagonal.unique atNext atI)
    have before : le i j := by
      rcases small with less | equal
      · exact lt_succ.mp less
      · exact (same equal).elim
    obtain ⟨middle,atMiddle⟩ := Diagonal.existsLookup plan j
    have step := built.2 j u middle
      (lt_of_lt_of_le (lt_succ_self j) inside) atNext atMiddle
    exact le_trans step.1
      (previous i middle v before
        (le_trans (.inl (lt_succ_self j)) inside) atMiddle atI)

theorem Plan.belowFirst (built : Plan R n start plan)
    (within : le i n) (value : Lookup plan i upper)
    (first : Lookup plan (num 0) lower) : le upper lower :=
  built.monotone (zero_le i) within value first

theorem Plan.startsBelowFirst (built : Plan R n start plan)
    (first : Lookup plan (num 0) lower) : le start lower :=
  built.belowFirst (.inr rfl) built.1 first

#print axioms existsPlan
#print axioms Plan.monotone
#print axioms Plan.startsBelowFirst
end LTF.RULES.RankTail.Windows
