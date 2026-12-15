import LTF.RULES.RankTailAtomicResponses
import LTF.RULES.RankTailResponseTruth

/-! Counter continuations use the same atomic family as the prefix
maximum. Failure of an eventual response yields a real fixed value
and update, and a later extendible prefix with a false body. A false
universal bit is not a premise of this construction. -/
namespace LTF.RULES.RankTail.AtomicResponses
open LTF.A.Model LTF.H6
open Tower (names)
open Choice (Next)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old i body env value updated : M}

def EventuallyTrue (h r seedP seedS k old c e : M) :=
  ∃ bound, ∀ cut fresh, le bound cut →
    Family h r seedP seedS cut fresh →
    ExtendibleTables.Prefix k old fresh → mark fresh c e

def Responds (h r seedP seedS k old i body env : M) :=
  ∀ value updated, names h value → Next env i value updated →
    EventuallyTrue h r seedP seedS k old body updated

theorem eventuallyDefined (h r seedP seedS k old : M) :
    Definable₂ (EventuallyTrue h r seedP seedS k old) := by
  unfold Definable₂ EventuallyTrue le
  repeat' first
    | apply app₂ (familyDefined h r seedP seedS)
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

theorem respondsDefined (h r seedP seedS k old i : M) :
    Definable₂ (Responds h r seedP seedS k old i) := by
  unfold Definable₂ Responds
  apply dp_all
  apply dp_all
  exact dp_imp (app₁ (Tower.defined h) (dt_var 1))
    (dp_imp (nextDef (dt_var 3) (dt_const i) (dt_var 1) (dt_var 0))
      (app₂ (eventuallyDefined h r seedP seedS k old) (dt_var 2) (dt_var 0)))

theorem EventuallyTrue.ofResponse
    (source : ResponsePrefixes.EventuallyTrue h r seedP seedS k old body env) :
    EventuallyTrue h r seedP seedS k old body env := by
  obtain ⟨bound,ready⟩ := source
  exact ⟨bound,fun cut fresh large good matching =>
    ready cut fresh large good.1 matching⟩

theorem Responds.ofResponse
    (source : ResponsePrefixes.Responds h r seedP seedS k old i body env) :
    Responds h r seedP seedS k old i body env :=
  fun value updated domain next =>
    EventuallyTrue.ofResponse (source value updated domain next)

/-- A failed eventual truth has counter tables above every requested
cut in this exact atomic family, with the whole old prefix retained. -/
theorem notEventually
    (failed : ¬ EventuallyTrue h r seedP seedS k old body env)
    (requested : M) :
    ∃ cut fresh, le requested cut ∧ Family h r seedP seedS cut fresh ∧
      ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env := by
  apply Classical.byContradiction
  intro none
  apply failed
  refine ⟨requested,?_⟩
  intro cut fresh large good matching
  apply Classical.byContradiction
  intro denied
  exact none ⟨cut,fresh,large,good,matching,denied⟩

/-- Finite prefix extraction keeps the actual counter bit as well as
every historical bit. The returned table can itself be continued. -/
theorem counterPrefix
    (failed : ¬ EventuallyTrue h r seedP seedS k old body env)
    (requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      lt (pair body env) cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧ AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh := by
  let Q := fun cut fresh : M => Family h r seedP seedS cut fresh ∧
    ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body env
  have defined : Definable₂ Q := by
    unfold Definable₂ Q
    exact dp_and
      (app₂ (familyDefined h r seedP seedS) (dt_var 0) (dt_var 1))
      (dp_and
        (app₂ (ExtendibleTables.prefixDefined k) (dt_const old) (dt_var 1))
        (dp_not (dp_mark (dt_var 1) (dt_const body) (dt_const env))))
  have closed : ExtendibleTables.Closed Q := by
    intro cut later fresh smaller good
    exact ⟨good.1.restrict smaller,good.2⟩
  have inhabited (cut : M) : ∃ fresh, Q cut fresh := by
    obtain ⟨later,fresh,large,good,matching,denied⟩ :=
      notEventually failed cut
    exact ⟨fresh,good.restrict large,matching,denied⟩
  let cut := S (add requested (add k (pair body env)))
  obtain ⟨fresh,good,continued⟩ :=
    ExtendibleTables.complete defined closed inhabited cut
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
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good.1.1
  exact ⟨cut,fresh,p,s,u,v,requestRoom,oldRoom,queryRoom,
    source,keep,left,right,table,good.1.2,good.2.1,good.2.2,
    continued.map (fun _ _ result => result.1)⟩

/-- The value and its least actual update are selected once. Every
subsequent cutoff can retain a false body in an extendible atomic
continuation of the same original prefix. -/
theorem notResponds
    (failed : ¬ Responds h r seedP seedS k old i body env) :
    ∃ value updated, names h value ∧ Next env i value updated ∧
      ∀ requested, ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
        lt (pair body updated) cut ∧
        Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
        RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
        GlobalFiniteTable h u v cut fresh ∧ AtomicTable h cut fresh ∧
        ExtendibleTables.Prefix k old fresh ∧ ¬ mark fresh body updated ∧
        ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh := by
  have counter : ∃ value updated, names h value ∧ Next env i value updated ∧
      ¬ EventuallyTrue h r seedP seedS k old body updated := by
    apply Classical.byContradiction
    intro none
    apply failed
    intro value updated domain next
    apply Classical.byContradiction
    intro denied
    exact none ⟨value,updated,domain,next,denied⟩
  obtain ⟨value,updated,domain,next,denied⟩ := counter
  exact ⟨value,updated,domain,next,fun requested => counterPrefix denied requested⟩

#print axioms eventuallyDefined
#print axioms Responds.ofResponse
#print axioms counterPrefix
#print axioms notResponds
end LTF.RULES.RankTail.AtomicResponses
