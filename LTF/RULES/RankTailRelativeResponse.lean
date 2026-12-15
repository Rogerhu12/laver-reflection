import LTF.RULES.RankTailAtomicCounter
import LTF.RULES.Definable3

/-! Eventual responses and actual counter continuations relative to a
fixed definable family. All finite coefficients carried by that family
remain fixed, including a failure graph and complete support projections. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Tower (names)
open Choice (Next)
variable {M : Type} [Ops M] [IsPA M]
variable {F G : M → M → Prop}
variable {h k old l base i body env value updated : M}

def EventuallyTrue (F : M → M → Prop) (k old c e : M) :=
  ∃ bound, ∀ cut fresh, le bound cut → F cut fresh →
    ExtendibleTables.Prefix k old fresh → mark fresh c e

def Responds (F : M → M → Prop) (h k old i body env : M) :=
  ∀ value updated, names h value → Next env i value updated →
    EventuallyTrue F k old body updated

theorem eventuallyDefined (defined : Definable₂ F) (k old : M) :
    Definable₂ (EventuallyTrue F k old) := by
  unfold Definable₂ EventuallyTrue le
  repeat' first
    | apply app₂ defined
    | apply app₂ (ExtendibleTables.prefixDefined k)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem respondsDefined (defined : Definable₂ F) (h k old i : M) :
    Definable₂ (Responds F h k old i) := by
  unfold Definable₂ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 1))
    (dp_imp (nextDef (dt_var 3) (dt_const i) (dt_var 1) (dt_var 0))
      (app₂ (eventuallyDefined defined k old) (dt_var 2) (dt_var 0)))

theorem responseUniform (defined : Definable₂ F) (h k old : M) :
    Definable₃ (Responds F h k old) := by
  unfold Definable₃ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 1))
    (dp_imp (nextDef (dt_var 4) (dt_var 2) (dt_var 1) (dt_var 0))
      (app₂ (eventuallyDefined defined k old) (dt_var 3) (dt_var 0)))

/-- Passing to a subfamily only strengthens eventual truth. -/
theorem EventuallyTrue.restrict
    (source : EventuallyTrue F k old body env)
    (use : ∀ cut table, G cut table → F cut table) :
    EventuallyTrue G k old body env := by
  obtain ⟨bound,ready⟩ := source
  exact ⟨bound,fun cut table large good matching =>
    ready cut table large (use cut table good) matching⟩

theorem Responds.restrict
    (source : Responds F h k old i body env)
    (use : ∀ cut table, G cut table → F cut table) :
    Responds G h k old i body env :=
  fun value updated domain next => (source value updated domain next).restrict use

theorem EventuallyTrue.ofPrefix (small : lt (pair body env) k)
    (yes : mark old body env) : EventuallyTrue F k old body env :=
  ⟨num 0,fun _ table _ _ matching => (matching (pair body env) small).mp yes⟩

theorem EventuallyTrue.atPrefix
    (stable : ExtendibleTables.Extendible F k old)
    (source : EventuallyTrue F k old body env)
    (small : lt (pair body env) k) : mark old body env := by
  obtain ⟨bound,ready⟩ := source
  obtain ⟨table,good,matching⟩ :=
    stable (add k bound) (le_add_right k bound)
  exact (matching (pair body env) small).mpr
    (ready (add k bound) table (le_add_left k bound) good matching)

/-- Enlarging the historical prefix retains every previous response.
This does not change the family or choose a new support graph. -/
theorem EventuallyTrue.after
    (source : EventuallyTrue F k old body env)
    (inside : le k l) (history : ExtendibleTables.Prefix k old base) :
    EventuallyTrue F l base body env := by
  obtain ⟨bound,ready⟩ := source
  exact ⟨bound,fun cut table large good matching =>
    ready cut table large good (history.trans (matching.restrict inside))⟩

theorem Responds.after
    (source : Responds F h k old i body env)
    (inside : le k l) (history : ExtendibleTables.Prefix k old base) :
    Responds F h l base i body env :=
  fun value updated domain next => (source value updated domain next).after inside history

theorem notEventually
    (failed : ¬ EventuallyTrue F k old body env) (requested : M) :
    ∃ cut fresh, le requested cut ∧ F cut fresh ∧
      ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env := by
  apply Classical.byContradiction
  intro none
  apply failed
  refine ⟨requested,?_⟩
  intro cut fresh large good matching
  apply Classical.byContradiction
  intro denied
  exact none ⟨cut,fresh,large,good,matching,denied⟩

/-- A genuine counter table can be chosen with an extendible prefix
inside the very same family. The counter bit and all previous bits
are retained in every subsequent extension of that prefix. -/
theorem counterPrefix (defined : Definable₂ F)
    (closed : ExtendibleTables.Closed F)
    (failed : ¬ EventuallyTrue F k old body env) (requested : M) :
    ∃ cut fresh, le requested cut ∧ le k cut ∧
      lt (pair body env) cut ∧ F cut fresh ∧
      ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env ∧
      ExtendibleTables.Extendible F cut fresh := by
  let Q := fun cut fresh : M => F cut fresh ∧
    ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env
  have dq : Definable₂ Q := by
    unfold Definable₂ Q
    exact dp_and
      (app₂ defined (dt_var 0) (dt_var 1))
      (dp_and
        (app₂ (ExtendibleTables.prefixDefined k) (dt_const old) (dt_var 1))
        (dp_not (dp_mark (dt_var 1) (dt_const body) (dt_const env))))
  have cq : ExtendibleTables.Closed Q := by
    intro cut later fresh smaller good
    exact ⟨closed smaller good.1,good.2⟩
  have inhabited (cut : M) : ∃ fresh, Q cut fresh := by
    obtain ⟨later,fresh,large,good,matching,denied⟩ :=
      notEventually failed cut
    exact ⟨fresh,closed large good,matching,denied⟩
  let cut := S (add requested (add k (pair body env)))
  obtain ⟨fresh,good,continued⟩ :=
    ExtendibleTables.complete dq cq inhabited cut
  have requestRoom : le requested cut :=
    le_trans (le_add_right requested (add k (pair body env)))
      (.inl (lt_succ_self _))
  have otherRoom : le (add k (pair body env)) cut :=
    le_trans (le_add_left requested (add k (pair body env)))
      (.inl (lt_succ_self _))
  have oldRoom : le k cut :=
    le_trans (le_add_right k (pair body env)) otherRoom
  have queryRoom : lt (pair body env) cut :=
    lt_of_le_of_lt
      (le_trans (le_add_left k (pair body env))
        (le_add_left requested (add k (pair body env))))
      (lt_succ_self _)
  exact ⟨cut,fresh,requestRoom,oldRoom,queryRoom,good.1,good.2.1,good.2.2,
    continued.map (fun _ _ result => result.1)⟩

theorem notResponds (defined : Definable₂ F)
    (closed : ExtendibleTables.Closed F)
    (failed : ¬ Responds F h k old i body env) :
    ∃ value updated, names h value ∧ Next env i value updated ∧
      ∀ requested, ∃ cut fresh, le requested cut ∧ le k cut ∧
        lt (pair body updated) cut ∧ F cut fresh ∧
        ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body updated ∧
        ExtendibleTables.Extendible F cut fresh := by
  have counter : ∃ value updated, names h value ∧ Next env i value updated ∧
      ¬ EventuallyTrue F k old body updated := by
    apply Classical.byContradiction
    intro none
    apply failed
    intro value updated domain next
    apply Classical.byContradiction
    intro denied
    exact none ⟨value,updated,domain,next,denied⟩
  obtain ⟨value,updated,domain,next,denied⟩ := counter
  exact ⟨value,updated,domain,next,
    fun requested => counterPrefix defined closed denied requested⟩

/-- The threshold is uniform over any internal finite interval of
actual values. Neither the family nor its fixed coefficients change. -/
theorem Responds.uniform (defined : Definable₂ F)
    (response : Responds F h k old i body env) (valueLimit : M) :
    ∃ threshold, ∀ cut, lt threshold cut → ∀ value, lt value valueLimit →
      names h value → ∀ updated fresh, Next env i value updated →
        F cut fresh → ExtendibleTables.Prefix k old fresh →
        mark fresh body updated := by
  let P := fun value cut =>
    names h value → ∀ updated fresh, Next env i value updated →
      F cut fresh → ExtendibleTables.Prefix k old fresh →
      mark fresh body updated
  have dp : Definable₂ P := by
    unfold Definable₂ P
    repeat' first
      | apply app₁ (Tower.defined h)
      | apply nextDef
      | apply app₂ defined
      | apply app₂ (ExtendibleTables.prefixDefined k)
      | apply dp_mark
      | apply dt_var
      | apply dt_const
      | apply dp_imp
      | apply dp_all
  have every (value : M) : Cutoff.Large (P value) := by
    by_cases domain : names h value
    · obtain ⟨updated,next⟩ := Choice.nextExists env i value
      obtain ⟨bound,ready⟩ := response value updated domain next
      refine ⟨bound,?_⟩
      intro cut higher _ other fresh step good matching
      have same : other = updated := Choice.nextUnique step next
      subst other
      exact ready cut fresh (le_of_lt higher) good matching
    · exact ⟨num 0,fun _ _ yes => (domain yes).elim⟩
  exact Cutoff.collect valueLimit P dp every

#print axioms responseUniform
#print axioms counterPrefix
#print axioms notResponds
#print axioms Responds.uniform
end LTF.RULES.RankTail.RelativeResponses
