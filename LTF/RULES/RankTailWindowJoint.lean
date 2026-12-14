import LTF.RULES.RankTailEventual
import LTF.RULES.RankTailQueryWindows
import LTF.A.HoldsCollection

/-! One challenge consumes every lower-rank joint hypothesis at
the windows of one actual internal plan. Both the windows and the
challenge are fixed before the mask response is chosen. -/
namespace LTF.RULES.RankTail.Windows
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {h plan r q b larger p s : M}

def Complete (h plan q b : M) :=
  ∀ window, Lookup plan q window →
    ∀ p s, Mask h b p s → RankPersistent.Closed q p s →
      ∃ t, GlobalFiniteTable h p s window t

theorem completeDefined (h plan : M) : Definable₂ (Complete h plan) := by
  unfold Definable₂ Complete RankPersistent.Closed
  repeat' first
    | apply maskDef h
    | apply lowerFamilyDef
    | apply app₄ (tableDefined h)
    | apply Assignment.dpLookup
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_or
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Complete.grow (all : Complete h plan q b) (more : le b larger) :
    Complete h plan q larger := by
  intro window read p s source closed
  exact all window read p s (weakenBound source more) closed

/-- Collection is over the model's entire internal interval below r.
The statement does not exchange a mask-dependent bound with the
choice of that mask. -/
theorem uniformChallenge (lowerJoint : ∀ q, lt q r → Joint h q)
    (plan requested : M) :
    ∃ b, le requested b ∧ ∀ q, lt q r → Complete h plan q b := by
  let P := fun q b : M => lt q r → Complete h plan q b
  have defined : Definable₂ P := by
    unfold Definable₂ P
    exact dp_imp (dp_lt (dt_var 0) (dt_const r))
      (app₂ (completeDefined h plan) (dt_var 0) (dt_var 1))
  have each : ∀ q, Cutoff.Large (P q) := by
    intro q
    by_cases smaller : lt q r
    · obtain ⟨window,atWindow⟩ := Diagonal.existsLookup plan q
      obtain ⟨threshold,tables⟩ := (lowerJoint q smaller).eventually window
      refine ⟨threshold,?_⟩
      intro challenge large _
      intro other atOther p s source closed
      have same : other = window := Diagonal.unique atOther atWindow
      subst other
      exact tables p s (weakenBound source (.inl large)) closed
    · exact ⟨num 0,fun _ _ low => (smaller low).elim⟩
  obtain ⟨limit,all⟩ := Cutoff.collect r P defined each
  let challenge := S (add limit requested)
  have large : lt limit challenge :=
    lt_of_le_of_lt (le_add_right limit requested) (lt_succ_self _)
  have enough : le requested challenge :=
    le_trans (le_add_left limit requested) (.inl (lt_succ_self _))
  exact ⟨challenge,enough,fun q small => all challenge large q small small⟩

/-- The selected response itself may be arbitrary. Every one of
its exact lower slices is checked at its already fixed window. -/
theorem completeSlice {u v window : M}
    (ready : Complete h plan q b) (source : Mask h b p s)
    (read : Lookup plan q window)
    (left : RankSlice.Slice p q u) (right : RankSlice.Slice s q v) :
    ∃ t, GlobalFiniteTable h u v window t :=
  ready window read u v (source.clip left right) (RankPersistent.closed left right)

/-- One fixed query prefix can also be used at every strict rank.
This is useful for a single mask's cross-key collision check. -/
theorem uniformBound (lowerJoint : ∀ q, lt q r → Joint h q)
    (cut requested : M) :
    ∃ b, le requested b ∧
      ∀ q, lt q r → ∀ p s, Mask h b p s → RankPersistent.Closed q p s →
        ∃ t, GlobalFiniteTable h p s cut t := by
  let P := fun q b : M => lt q r →
    ∀ p s, Mask h b p s → RankPersistent.Closed q p s →
      ∃ t, GlobalFiniteTable h p s cut t
  have defined : Definable₂ P := by
    unfold Definable₂ P RankPersistent.Closed
    repeat' first
      | apply maskDef h
      | apply lowerFamilyDef
      | apply app₄ (tableDefined h)
      | apply dp_mark
      | apply dt_var
      | apply dt_const
      | apply dp_lt
      | apply dp_and
      | apply dp_or
      | apply dp_imp
      | apply dp_all
      | apply dp_ex
  have each : ∀ q, Cutoff.Large (P q) := by
    intro q
    by_cases smaller : lt q r
    · obtain ⟨threshold,tables⟩ := (lowerJoint q smaller).eventually cut
      exact ⟨threshold,fun challenge large _ p s source closed =>
        tables p s (weakenBound source (.inl large)) closed⟩
    · exact ⟨num 0,fun _ _ low => (smaller low).elim⟩
  obtain ⟨limit,all⟩ := Cutoff.collect r P defined each
  let challenge := S (add limit requested)
  have large : lt limit challenge :=
    lt_of_le_of_lt (le_add_right limit requested) (lt_succ_self _)
  have enough : le requested challenge :=
    le_trans (le_add_left limit requested) (.inl (lt_succ_self _))
  exact ⟨challenge,enough,fun q small => all challenge large q small small⟩

#print axioms uniformBound
#print axioms completeDefined
#print axioms uniformChallenge
#print axioms completeSlice
end LTF.RULES.RankTail.Windows
