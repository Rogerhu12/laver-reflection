import LTF.RULES.BinderGlobalRules
import LTF.RULES.DistRank

/-! A concrete remaining-binder violation has a safe new head:
its body is true at every actual update in the same global Boolean
reading, and no old negative source can have that head's value key.
The table's false head is never identified with an old negative sign. -/
namespace LTF.RULES.BinderRepair
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF Absent)
open BinderFilter (Table)
open BinderGlobal (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {h i j e f g a b c key k t z : M}

theorem body (table : Table h i e k t) (wa : WF a) (wb : WF b)
    (absent : Absent j a)
    (major : Read h i e k t (atom 4 j (atom 3 a b)) e)
    (premise : Read h i e k t a e)
    (domain : names h z) (step : Assignment.Change e j z f) :
    Read h i e k t b f := by
  have both := BinderGlobal.universal table (RawTree.wfImpIntro wa wb) major domain step
  have first := (BinderGlobal.fresh wa absent step).mp premise
  exact (BinderGlobal.implication h i e k t a b f).mp both first

/-- Exclusion ranges over every admitted source spelling and source
assignment, not only the literal queried head at the root assignment. -/
theorem noNegativeImage (table : Table h i e k t)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (major : Read h i e k t (atom 4 j (atom 3 a b)) e)
    (premise : Read h i e k t a e)
    (wc : WF c) (admitted : Assignment.Admissible (names h) g)
    (targetGraph : Key.Graph (num 0) e (atom 4 j b) key)
    (sourceGraph : Key.Graph (num 0) g c key)
    (negative : Free.Negative (names h) (chart selector) c g) : False := by
  obtain ⟨scope,bodyKey,rfl,adds,targetBody⟩ := targetGraph.all
  obtain ⟨d,scope',rfl,adds',sourceBody⟩ := sourceGraph.outputAll
  have moved := sourceBody.changeScope (fun q => (adds' q).trans (adds q).symm)
  obtain ⟨z,domain,_,g',next,denied⟩ := Free.selectorCounter negative
  obtain ⟨f,change⟩ := Assignment.replaceName j z e
  have yes := body table wa wb absent major premise domain change
  obtain ⟨p,left⟩ := Key.total f b (num 0)
  obtain ⟨q,right⟩ := Key.total g' d (num 0)
  have same := Key.release wb adds change next.1 targetBody moved left right
  have trueKey := (BinderGlobal.readAt left).mp yes
  have no := (BinderGlobal.signs table (NormImages.wfAll wc)
    (Assignment.preserves admitted domain next.1) right).2 denied
  exact no (same ▸ trueKey)

theorem fromBits (table : Table h i e k t)
    (admitted : Assignment.Admissible (names h) e)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (small : lt (DistGeneral.code j a b) k)
    (major : bit t (atom 4 j (atom 3 a b))) (premise : bit t a) :
    (∀ z, names h z → ∀ f, Assignment.Change e j z f → Read h i e k t b f) ∧
    (∀ c g key, WF c → Assignment.Admissible (names h) g →
      Key.Graph (num 0) e (atom 4 j b) key → Key.Graph (num 0) g c key →
      ¬ Free.Negative (names h) (chart selector) c g) := by
  have majorSmall : lt (atom 4 j (atom 3 a b)) k :=
    lt_trans (Choice.leftSmall 3 (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b))) small
  have innerSmall : lt (atom 3 a (atom 4 j b)) k :=
    lt_trans (Choice.rightSmall 3 (atom 4 j (atom 3 a b))
      (atom 3 a (atom 4 j b))) small
  have firstSmall : lt a k :=
    lt_trans (Choice.leftSmall 3 a (atom 4 j b)) innerSmall
  have head := (BinderGlobal.atRoot table admitted
    (RawTree.wfAllIntro j (RawTree.wfImpIntro wa wb)) majorSmall).mpr major
  have first := (BinderGlobal.atRoot table admitted wa firstSmall).mpr premise
  exact ⟨fun z domain f change => body table wa wb absent head first domain change,
    fun c g key wc valid left right => noNegativeImage table wa wb absent
      head first wc valid left right⟩

#print axioms noNegativeImage
#print axioms fromBits
end LTF.RULES.BinderRepair
