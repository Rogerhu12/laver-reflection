import LTF.RULES.RankTailMinimumWindow
import LTF.RULES.RankTailLocalObstruction
import LTF.RULES.RankTailTableCode
import LTF.RULES.KeyShape

/-! Encode the very same atomic response table and read its actual
strict slices. Only ranks at or below the response ceiling are used.
The original family, table, full old prefix and continuation remain
unchanged. Negative safety is consumed at its literal point bound. -/
namespace LTF.RULES.RankTail.ActualReading
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h challenge ceiling p s u v a b q cut t z body e : M}

/-- A lower slice is a literal subset of the actual ceiling slice.
No validity beyond that ceiling is inferred from the table. -/
theorem sliceSigns
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (table : GlobalFiniteTable h u v cut t)
    (matching : ∀ code env, WF code → Assignment.Admissible (names h) env →
      lt (pair code env) cut →
      (Truncate.Read (Coded.Terminal z) code env ↔ mark t code env))
    (innerLeft : RankSlice.Slice p q a) (innerRight : RankSlice.Slice s q b)
    (inside : le q ceiling) (typed : Assignment.Admissible (names h) e)
    (point : lt (pair body e) cut) :
    RowRead.Signs (Coded.Terminal z) a b e (S body) := by
  intro code small
  have query := MultiArchiveMax.pointSmall (lt_succ.mp small) point
  constructor
  · intro hit
    have formed := (innerLeft.member hit).1
    have actual := (innerLeft.mono left inside) code e hit
    exact (matching code e formed typed query).mpr
      ((table.asserts typed query).1 actual)
  · intro hit yes
    have formed := (innerRight.member hit).1
    have actual := (innerRight.mono right inside) code e hit
    exact (table.asserts typed query).2 actual
      ((matching code e formed typed query).mp yes)

/-- A key of a universal can only be read from a universal with the
same binder. Thus literal universal-source exclusion controls every
negative source spelling at the given query. -/
theorem negativeKeyExcluded {limit rootEnv binder rootBody chosen : M}
    (safe : ResponsePrefixes.NoNegativeBelow h limit s chosen)
    (root : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (typed : Assignment.Admissible (names h) e)
    (point : lt (pair body e) limit) :
    ∀ code, lt code (S body) → mark s code e →
      ¬ Key.Graph (num 0) e code chosen := by
  obtain ⟨scope,key,rfl,_,_⟩ := root.all
  intro code small hit graph
  obtain ⟨child,otherScope,equal,_,_⟩ := graph.outputAll
  subst code
  exact safe binder child e
    (MultiArchiveMax.pointSmall (lt_succ.mp small) point) typed graph hit

/-- The old signs here come from the original actual table, not a
separately postulated reading. The safety point bound is explicit. -/
theorem protectedNoSignFault {limit rootEnv binder rootBody chosen raised : M}
    (source : Mask h challenge p s)
    (left : RankSlice.Slice p ceiling u) (right : RankSlice.Slice s ceiling v)
    (table : GlobalFiniteTable h u v cut t)
    (matching : ∀ code env, WF code → Assignment.Admissible (names h) env →
      lt (pair code env) cut →
      (Truncate.Read (Coded.Terminal z) code env ↔ mark t code env))
    (innerLeft : RankSlice.Slice p q a) (innerRight : RankSlice.Slice s q b)
    (inside : le q ceiling) (typed : Assignment.Admissible (names h) e)
    (point : lt (pair body e) cut)
    (safe : ResponsePrefixes.NoNegativeBelow h limit s chosen)
    (root : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (safePoint : lt (pair body e) limit) :
    ¬ LocalObstruction.SignFault
      (Patch.Protected.Terminal (Coded.Terminal z) h p raised chosen)
      p s q e (S body) :=
  LocalObstruction.protectedNoSignFault source innerLeft innerRight
    (Coded.terminalDefined z) typed
    (sliceSigns left right table matching innerLeft innerRight inside typed point)
    (negativeKeyExcluded safe root typed safePoint)

#print axioms sliceSigns
#print axioms negativeKeyExcluded
#print axioms protectedNoSignFault
end LTF.RULES.RankTail.ActualReading

namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h ceiling seedP seedS bottom old : M}

/-- All returned data belong to the same chosen F continuation.
The encoded reading agrees with its table throughout the new cut.
Protected signs are certified only within the old safe window and
only at ranks at or below the actual ceiling. -/
theorem Minimum.safeWindowReading
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (selected : Minimum F h bottom bottom old)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (within : le selected.degree ceiling) (requested : M) :
    ∃ cut fresh p s u v bound z,
      le requested cut ∧ le bottom cut ∧ F cut fresh ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p ceiling u ∧ RankSlice.Slice s ceiling v ∧
      GlobalFiniteTable h u v cut fresh ∧
      AtomicResponses.AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix bottom old fresh ∧
      ExtendibleTables.Extendible F cut fresh ∧
      ResponsePrefixes.NoNegativeBelow h bottom s selected.key ∧
      lt z (pow (num 2) bound) ∧
      (∀ code env, WF code → Assignment.Admissible (names h) env →
        lt (pair code env) cut →
        (Truncate.Read (Coded.Terminal z) code env ↔ mark fresh code env)) ∧
      (∀ q a b body env, RankSlice.Slice p q a → RankSlice.Slice s q b →
        le q ceiling → Assignment.Admissible (names h) env →
        lt (pair body env) cut →
        RowRead.Signs (Coded.Terminal z) a b env (S body)) ∧
      (∀ q body env raised, le q ceiling →
        Assignment.Admissible (names h) env → lt (pair body env) bottom →
        ¬ LocalObstruction.SignFault
          (Patch.Protected.Terminal (Coded.Terminal z) h p raised selected.key)
          p s q env (S body)) ∧
      ∀ head tail env, FiniteCut.AtWindow bottom head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head selected.key → mark fresh tail env := by
  obtain ⟨cut,fresh,p,s,u,v,after,above,good,source,keep,left,right,
    table,atoms,history,stable,safe,tails⟩ :=
    Minimum.safeWindow defined closed selected actual within requested
  obtain ⟨bound,z,small,matching⟩ := Coded.encodeTable table atoms.tableAtoms
  refine ⟨cut,fresh,p,s,u,v,bound,z,after,above,good,source,keep,left,right,
    table,atoms,history,stable,safe,small,matching,?_,?_,tails⟩
  · intro q a b body env innerLeft innerRight inside typed point
    exact ActualReading.sliceSigns left right table matching
      innerLeft innerRight inside typed point
  · intro q body env raised inside typed point
    obtain ⟨a,innerLeft⟩ := RankSlice.clip p q
    obtain ⟨b,innerRight⟩ := RankSlice.clip s q
    exact ActualReading.protectedNoSignFault source left right table matching
      innerLeft innerRight inside typed (lt_of_lt_of_le point above)
      safe selected.graph point

#print axioms Minimum.safeWindowReading
end LTF.RULES.RankTail.RelativeResponses
