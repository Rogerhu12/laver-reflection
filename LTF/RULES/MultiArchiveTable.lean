import LTF.RULES.MultiArchiveLogical

/-! One internally finite table records the common reading at source
pairs from many assignments. All Boolean rules, checked raw laws and
ticket-certified catalogue rows use this same table. The support
preservation statement is explicitly restricted to WF source codes. -/
namespace LTF.RULES.MultiArchiveTable
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart negCode)
open Tower (names selector)
open LTF.LA2.Checker (WF)
open MultiArchive (Read)
open MultiArchiveMax (Maximal)
variable {M : Type} [Ops M] [IsPA M]
variable {h archive cut t e a b c o p s : M}

def Table (h archive cut t : M) :=
  ∀ c e, lt (pair c e) cut → (mark t c e ↔ Read h archive c e)

theorem defined (h archive : M) : Definable₂ (Table h archive) := by
  unfold Definable₂ Table
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact dp_lt (dt_pair (dt_var 1) (dt_var 0)) (dt_var 2)
  exact dp_iff (dp_mark (dt_var 3) (dt_var 1) (dt_var 0))
    (app₂ (MultiArchive.defined h archive) (dt_var 1) (dt_var 0))

theorem complete (h archive cut : M) : ∃ t, Table h archive cut t := by
  let Q := fun point : M => ∃ c e,
    point = pair c e ∧ Read h archive c e
  have dp : Definable Q := by
    unfold Definable Q
    apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (dt_pair (dt_var 1) (dt_var 0)))
      (app₂ (MultiArchive.defined h archive) (dt_var 1) (dt_var 0))
  obtain ⟨t,put,get⟩ := B.HeadCheck.table dp cut
  refine ⟨t,?_⟩
  intro c e small
  constructor
  · intro hit
    obtain ⟨d,f,equal,yes⟩ := get (pair c e) hit
    obtain ⟨sameCode,sameEnv⟩ := pair_inj equal
    subst d f
    exact yes
  · intro yes
    exact put (pair c e) small ⟨c,e,rfl,yes⟩

theorem Table.negative (table : Table h archive cut t)
    (small : lt (pair (negCode c) e) cut) :
    mark t (negCode c) e ↔ ¬ mark t c e := by
  have child := MultiArchiveMax.pointSmall (.inl (Choice.negSmall c)) small
  exact (table _ _ small).trans
    ((MultiArchive.negation h archive c e).trans (not_congr (table c e child).symm))

theorem Table.implication (table : Table h archive cut t)
    (small : lt (pair (atom 3 a b) e) cut) :
    mark t (atom 3 a b) e ↔ (mark t a e → mark t b e) := by
  have left := MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a b)) small
  have right := MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 a b)) small
  exact (table _ _ small).trans ((MultiArchive.implication h archive a b e).trans
    (imp_congr (table a e left).symm (table b e right).symm))

theorem Table.logical (table : Table h archive cut t)
    (best : Maximal h cut archive) (admitted : Assignment.Admissible (names h) e)
    (checked : LA2.Checker.Cases o c) (small : lt (pair c e) cut) :
    mark t c e :=
  (table c e small).mpr (MultiArchiveLogical.logical best admitted checked small)

theorem Table.built (table : Table h archive cut t)
    (best : Maximal h cut archive) (admitted : Assignment.Admissible (names h) e)
    (checked : RawCatalogue.Built o c) (small : lt (pair c e) cut) :
    mark t c e :=
  (table c e small).mpr (MultiArchiveLogical.built best admitted checked small)

/-- The quantified body may be queried outside the finite table.
It is evaluated in the very same archive reading, not a new model. -/
theorem Table.universalIff {j : M} (table : Table h archive cut t)
    (best : Maximal h cut archive) (wf : WF a)
    (small : lt (pair (atom 4 j a) e) cut) :
    mark t (atom 4 j a) e ↔
      ∀ z, names h z → ∀ f, Assignment.Change e j z f → Read h archive a f :=
  (table _ _ small).trans (MultiArchiveMax.universalIff best wf small)

theorem Table.counter {j : M} (table : Table h archive cut t)
    (best : Maximal h cut archive) (wf : WF a)
    (small : lt (pair (atom 4 j a) e) cut) (no : ¬ mark t (atom 4 j a) e) :
    ∃ z, names h z ∧ ∃ f, Assignment.Change e j z f ∧ ¬ Read h archive a f :=
  MultiArchiveMax.counter best wf small (fun yes => no ((table _ _ small).mpr yes))

theorem Table.signs (table : Table h archive cut t)
    (best : Maximal h cut archive) (wf : WF c)
    (admitted : Assignment.Admissible (names h) e) (small : lt (pair c e) cut) :
    (Free.Positive (names h) (chart selector) c e → mark t c e) ∧
    (Free.Negative (names h) (chart selector) c e → ¬ mark t c e) :=
  ⟨fun yes => (table c e small).mpr
      (MultiArchive.oldPositive best.candidate.2.1 wf admitted yes),
    fun no hit => MultiArchive.oldNegative best.candidate.2.1 wf admitted no
      ((table c e small).mp hit)⟩

theorem Table.support (table : Table h archive cut t)
    (best : Maximal h cut archive)
    (live : Stable.Live (names h) (chart selector) p s)
    (wf : WF c) (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) cut) :
    (mark p c e → mark t c e) ∧ (mark s c e → ¬ mark t c e) :=
  ⟨fun yes => (table.signs best wf admitted small).1
      (live.positive (Free.byPositive yes)),
    fun no => (table.signs best wf admitted small).2
      (live.negative (Free.byNegative no))⟩

theorem Table.self {x : M} (table : Table h archive cut t)
    (best : Maximal h cut archive) (admitted : Assignment.Admissible (names h) e)
    (wf : WF a) (small : lt (pair (atom 4 x a) e) cut)
    (yes : mark t (atom 4 x a) e) : mark t a e := by
  have lower := MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 4 x a)) small
  exact (table a e lower).mpr (MultiArchive.self best.candidate.2.1
    best.candidate.2.2 admitted wf ((table _ _ small).mp yes))

/-- One selected archive and one coded table cover every queried
source pair. No pointwise re-selection of either object is used. -/
theorem joint (h cut : M) :
    ∃ archive t, Maximal h cut archive ∧ Table h archive cut t ∧
      ∀ e o c, Assignment.Admissible (names h) e →
        (LA2.Checker.Cases o c ∨ RawCatalogue.Built o c) →
        lt (pair c e) cut → mark t c e := by
  obtain ⟨archive,best⟩ := MultiArchiveMax.complete h cut
  obtain ⟨t,table⟩ := complete h archive cut
  exact ⟨archive,t,best,table,fun e o c admitted checked small =>
    checked.elim (fun raw => table.logical best admitted raw small)
      (fun compiled => table.built best admitted compiled small)⟩

#print axioms complete
#print axioms Table.support
#print axioms Table.self
#print axioms joint
end LTF.RULES.MultiArchiveTable
