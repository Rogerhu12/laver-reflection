import LTF.RULES.RankTailDef
import LTF.RULES.RankTailCollision
import LTF.RULES.CheckedCatalogue

/-! One finite source-pair table and its actual local projections.
Every requested point has a checked table through its successor code,
and all those tables agree with the same pair-coded table. This is an
interface for a joint completion theorem, not a nonemptiness assumption
hidden inside the definition of Mask or Live. -/
namespace LTF.RULES.RankTail
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s u v e f c d k cut smaller t key : M} {P : Prop}

def LocalTable (p s e k t : M) :=
  ∃ a, CheckedTables.Family p s e k a ∧
    ∀ c, lt c k → (bit a c ↔ mark t c e)

def Coherent (h cut t : M) :=
  ∀ c e d f key, lt (pair c e) cut → lt (pair d f) cut →
    WF c → WF d →
    Assignment.Admissible (names h) e → Assignment.Admissible (names h) f →
    Key.Graph (num 0) e c key → Key.Graph (num 0) f d key →
      (mark t c e ↔ mark t d f)

def GlobalFiniteTable (h p s cut t : M) :=
  (∀ c e, Assignment.Admissible (names h) e → lt (pair c e) cut →
    LocalTable p s e (S c) t) ∧ Coherent h cut t

theorem tableDefined (h : M) :
    Definable₄ (fun p s cut t => GlobalFiniteTable h p s cut t) := by
  unfold Definable₄ GlobalFiniteTable LocalTable Coherent S
  repeat' first
    | apply familyDef
    | apply SelfInner.admittedDef
    | apply app₁ NormImages.wfDefined
    | apply app₄ Key.defGraph
    | apply dp_bit
    | apply dp_mark
    | apply dt_pair
    | apply dt_add
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_iff
    | apply dp_all
    | apply dp_ex

theorem LocalTable.pull (table : LocalTable p s e k t)
    (keep : Free.Includes u v p s) : LocalTable u v e k t := by
  obtain ⟨a,good,matching⟩ := table
  exact ⟨a,good.pull keep,matching⟩

theorem GlobalFiniteTable.pull (table : GlobalFiniteTable h p s cut t)
    (keep : Free.Includes u v p s) : GlobalFiniteTable h u v cut t :=
  ⟨fun c e admitted small => (table.1 c e admitted small).pull keep,table.2⟩

theorem GlobalFiniteTable.restrict (table : GlobalFiniteTable h p s cut t)
    (bound : le smaller cut) : GlobalFiniteTable h p s smaller t := by
  refine ⟨fun c e admitted small =>
    table.1 c e admitted (lt_of_lt_of_le small bound),?_⟩
  intro c e d f key left right
  exact table.2 c e d f key
    (lt_of_lt_of_le left bound) (lt_of_lt_of_le right bound)

theorem LocalTable.forces (table : LocalTable p s e k t)
    (small : lt c k) (forced : LocalForces p s c e P) :
    mark t c e ↔ P := by
  obtain ⟨a,good,matching⟩ := table
  exact (matching c small).symm.trans
    (forced a (good.restrict (succ_le_of_lt small)))

theorem GlobalFiniteTable.forces (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) (forced : LocalForces p s c e P) :
    mark t c e ↔ P :=
  (table.1 c e admitted small).forces (lt_succ_self c) forced

theorem GlobalFiniteTable.asserts (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) :
    (mark p c e → mark t c e) ∧ (mark s c e → ¬ mark t c e) := by
  obtain ⟨a,good,matching⟩ := table.1 c e admitted small
  have signs := good.1.2 c (lt_succ_self c)
  exact ⟨fun hit => (matching c (lt_succ_self c)).mp (signs.1 hit),
    fun hit yes => signs.2 hit ((matching c (lt_succ_self c)).mpr yes)⟩

theorem GlobalFiniteTable.logical {o : M}
    (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) (checked : LA2.Checker.Cases o c) :
    mark t c e := by
  obtain ⟨a,good,matching⟩ := table.1 c e admitted small
  exact (matching c (lt_succ_self c)).mp (good.logical checked (lt_succ_self c))

theorem GlobalFiniteTable.built {o : M}
    (table : GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) (checked : RawCatalogue.Built o c) :
    mark t c e := by
  obtain ⟨a,good,matching⟩ := table.1 c e admitted small
  exact (matching c (lt_succ_self c)).mp
    (CheckedCatalogue.built good checked (lt_succ_self c))

/-- Extracting a table for one query does not reselect the joint table. -/
theorem localCompletion
    (joint : ∀ cut, ∃ t, GlobalFiniteTable h p s cut t)
    (admitted : Assignment.Admissible (names h) e) (k : M) :
    ∃ a, CheckedTables.Family p s e k a := by
  obtain ⟨t,table⟩ := joint (S (pair k e))
  obtain ⟨a,good,_⟩ := table.1 k e admitted (lt_succ_self (pair k e))
  exact ⟨a,good.restrict (.inl (lt_succ_self k))⟩

/-- This consumer uses the actual four strict slices, the common body
key and both concrete update assignments from the collision reduction.
Its premise is precisely one lower-level joint table for a support
containing both slices. -/
theorem Queries.jointConflict
    {r bound leftYes leftNo rightYes rightNo a b i : M}
    (queries : Queries h r bound leftYes leftNo rightYes rightNo a b e f i)
    (table : GlobalFiniteTable h p s bound t)
    (leftKeep : Free.Includes queries.leftYes queries.leftNo p s)
    (rightKeep : Free.Includes queries.rightYes queries.rightNo p s) : False := by
  obtain ⟨left,leftTable,leftMatch⟩ :=
    (table.pull leftKeep).1 a queries.leftEnv queries.leftAdmitted queries.leftSmall
  obtain ⟨right,rightTable,rightMatch⟩ :=
    (table.pull rightKeep).1 b queries.rightEnv queries.rightAdmitted queries.rightSmall
  have same := table.2 a queries.leftEnv b queries.rightEnv queries.bodyKey
    queries.leftSmall queries.rightSmall queries.leftMember.1 queries.rightMember.1
    queries.leftAdmitted queries.rightAdmitted queries.leftGraph queries.rightGraph
  exact queries.conflict ⟨left,right,leftTable,rightTable,
    (leftMatch a (lt_succ_self a)).trans
      (same.trans (rightMatch b (lt_succ_self b)).symm)⟩

#print axioms tableDefined
#print axioms GlobalFiniteTable.asserts
#print axioms GlobalFiniteTable.logical
#print axioms localCompletion
#print axioms Queries.jointConflict
end LTF.RULES.RankTail
