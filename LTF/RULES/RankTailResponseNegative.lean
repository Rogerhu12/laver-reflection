import LTF.RULES.RankTailResponsePrefixes

/-! Actual negative sources constrain every persistent response
prefix. Universal sources at the slicing boundary are handled by
their real selector witnesses and the checked self law at the updated
assignment; no false table bit is used to invent a negative source. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t c e : M}

/-- Updating its own bound name leaves the whole universal key
unchanged, including when the assignment codes differ. -/
theorem headChange {i body value updated key : M}
    (graph : Key.Graph (num 0) e (atom 4 i body) key)
    (change : Assignment.Change e i value updated) :
    Key.Graph (num 0) updated (atom 4 i body) key := by
  obtain ⟨scope,bodyKey,equal,adds,bodyGraph⟩ := graph.all
  have hidden : bit scope i := (adds i).mpr (.inr rfl)
  have moved := bodyGraph.protectedChange hidden change
  rw [equal]
  exact Conditional.rebind adds moved

private theorem tableSelf {u v bound tab i body env : M}
    (table : GlobalFiniteTable h u v bound tab)
    (formed : WF body) (admitted : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 4 i body) env) bound)
    (yes : mark tab (atom 4 i body) env) : mark tab body env := by
  obtain ⟨row,checked,matching⟩ := table.1 (atom 4 i body) env admitted small
  have top := lt_succ_self (atom 4 i body)
  have root := (matching (atom 4 i body) top).mpr yes
  have bodyBit := checked.2.2.2.2.1 i body formed top root
  exact (matching body (lt_trans (Choice.rightSmall 4 i body) top)).mp bodyBit

theorem belowNegative
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedS c e) (member : RankSlice.Family r c)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair c e) k) : ¬ mark t c e := by
  intro yes
  obtain ⟨later,fresh,p,s,u,v,_,above,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable k
  have actual : mark v c e := right.keeps member (keep.2 c e marked)
  have negative := (table.asserts admitted (lt_of_lt_of_le small above)).2 actual
  exact negative ((matching (pair c e) small).mp yes)

/-- The same proof covers any negative universal of degree at most
the slicing boundary. Its selector and all possible least updates are
bounded before the later Mask is requested. -/
theorem negativeUniversal {q i body : M}
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedS (atom 4 i body) e)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (admitted : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 4 i body) e) k) : ¬ mark t (atom 4 i body) e := by
  intro yes
  obtain ⟨updates,bounded⟩ := nextValueBound e i (witnessLimit e body)
  let formula := atom 4 i body
  let requested := pair (S formula) updates
  obtain ⟨later,fresh,p,s,u,v,after,above,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable requested
  have actual : mark s (atom 4 i body) e := keep.2 _ _ marked
  have formed : WF (atom 4 i body) := source.formed (.inr actual)
  have bodyWF : WF body := NormImages.wfAll formed
  obtain ⟨value,domain,selected,updated,next,forced⟩ :=
    ((source (atom 4 i body) e (.inr actual)).2.2.2
      i body q rfl rank).2 actual
  have updateSmall := bounded value updated (selectorSmall selected) next
  have headSmall : lt (pair (atom 4 i body) updated) later :=
    lt_of_lt_of_le (pair_lt_pair (lt_succ_self formula) updateSmall) after
  have bodySmall : lt (pair body updated) later :=
    MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 4 i body)) headSmall
  have typed := Assignment.preserves admitted domain next.1
  have noBody : ¬ mark fresh body updated := fun positive =>
    (table.forces typed bodySmall
      (FiniteMarked.TailForces.onHigher forced within left right)).mp positive
  obtain ⟨key,original⟩ := Key.total e (atom 4 i body) (num 0)
  have changed := headChange original next.1
  have trueRoot := (matching (pair (atom 4 i body) e) small).mp yes
  have trueUpdated := (table.2 (atom 4 i body) e (atom 4 i body) updated key
    (lt_of_lt_of_le small above) headSmall formed formed admitted typed original changed).mp trueRoot
  exact noBody (tableSelf table bodyWF typed headSmall trueUpdated)

#print axioms headChange
#print axioms belowNegative
#print axioms negativeUniversal
end LTF.RULES.RankTail.ResponsePrefixes
