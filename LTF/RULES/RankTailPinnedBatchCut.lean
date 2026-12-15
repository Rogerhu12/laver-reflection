import LTF.RULES.RankTailPinnedBatch
import LTF.RULES.RankTailPinnedFirstCut
import LTF.RULES.RankTailBatchRefutationCut

/-! Consume a complete response batch in the original fixed graph.
All newly raised keys are answered by one actual pinned table and
excluded from that same representation's negative slice. -/
namespace LTF.RULES.RankTail.FiniteRefutation
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]

theorem Certificate.safeNegativeKey
    {h u v s r a d rows cut k columns q chosen old keyCut graph key : M}
    (certificate : Certificate h u v rows cut k columns q chosen old keyCut graph)
    (sources : Sources graph a d)
    (right : RankSlice.Slice s r v)
    (safe : ResponsePrefixes.NoNegativeBelow h cut s key)
    (universal : Truncate.Universal key) :
    ∀ c e, mark d c e → ¬ Key.Graph (num 0) e c key := by
  intro c e marked origin
  have used := certificate.usedNegative ((sources.2 c e).mp marked)
  obtain ⟨i,bodyKey,shape⟩ := universal
  have shaped : Key.Graph (num 0) e c
      (atom 4 (Key.boundKey i) bodyKey) := shape ▸ origin
  obtain ⟨body,scope,code,_,_⟩ := shaped.outputAll
  subst c
  exact safe i body e used.1 used.2.1 origin (right.forget used.2.2)

namespace Pinned
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open RelativeResponses.Pattern (Saturated Batch)
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d queryCut batch : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

local notation "StateHere" => Saturated FamilyHere h k l base

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

theorem batchFirstCut
    (selected : MinimumHere)
    (sameDegree : selected.degree = q) (sameKey : selected.key = chosen)
    (state : StateHere) (records : Batch state.code base q batch)
    (box : Queries rows goalCut k queryCut)
    (catalog : FiniteCut.Catalogue goalCut rows)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (inside : le k l) (history : ExtendibleTables.Prefix k old base)
    (room : le goalCut limit) (within : le q r) :
    ∃ c e i body rank,
      lt (pair c e) goalCut ∧ Assignment.Admissible (names h) e ∧
      mark a c e ∧ Used 0 graph c e ∧ c = atom 4 i body ∧
      Degree c rank ∧ lt q rank ∧ lt rank r := by
  have atQ : Degree (atom 4 selected.binder selected.body) q :=
    by simpa only [sameDegree] using selected.rank
  have origin : Key.Graph (num 0) selected.env
      (atom 4 selected.binder selected.body) chosen := by simpa only [sameKey] using selected.graph
  have chosenIn : bit batch chosen :=
    Batch.member state records selected.small selected.formed selected.typed atQ
      selected.denied origin (selectedResponds selected.formed selected.typed origin)
  have ranked := Batch.atRank state records
  have batchBound : ∀ key, bit batch key → lt key keyCut := by
    intro key added
    obtain ⟨i,body,env,point,_,_,_,_,origin,_⟩ := Batch.responses state records added
    exact keys _ _ _ (lt_of_lt_of_le point box.2.1) origin
  have every (requested : M) : ∃ table, FamilyHere requested table := by
    obtain ⟨table,good,_⟩ := state.stable (add state.cut requested)
      (le_add_right state.cut requested)
    exact ⟨table,Family.restrict good (le_add_left state.cut requested)⟩
  obtain ⟨cut,fresh,after,_,good,_,_,ready,safe⟩ :=
    batchAnswer selected sameDegree state records inside within (add goalCut queryCut)
  obtain ⟨actual,p,s,u,v,large,above,goalRoom,windowRoom,pairRoom,
    mask,keep,left,right,table,atoms,matching,record,positive,negative,
    readyChosen,safeChosen⟩ := good
  have certificate := Record.certificate record
  obtain ⟨usedP,usedS,_,_,sources⟩ := collectSources certificate
  have persistent := (cofinal every).usedRanked sources
  have usedFormed : ∀ c e, mark usedP c e ∨ mark usedS c e → WF c :=
    fun c e hit => persistent.live.formed hit
  have enough : le queryCut actual :=
    le_trans (le_trans (le_add_left goalCut queryCut) after) large
  obtain ⟨z,bounded,signs,checked,reading⟩ :=
    encodeQueries keys (table.restrict enough) (atoms.restrict enough)
      usedFormed (certificate.usedIncludes sources) box catalog.valid
  have oldHistory : ExtendibleTables.Prefix k old fresh :=
    history.trans (matching.restrict inside)
  have oldReading : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) k →
      (mark old c e ↔ Truncate.Read (Coded.Terminal z) c e) := by
    intro c e wf typed point
    exact (oldHistory (pair c e) point).trans
      (reading c e wf typed (lt_of_lt_of_le point box.2.1)).symm
  have own : ∀ key, bit batch key →
      ∀ head tail env, FiniteCut.At rows head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head key →
        Truncate.Read (Coded.Terminal z) tail env := by
    intro key added head tail env row typed headKey
    obtain ⟨headSmall,tailSmall,envSmall,law⟩ := (catalog head tail env).mp row
    have yes := ready key added head tail env
      (lt_of_lt_of_le headSmall (le_add_right goalCut queryCut))
      (lt_of_lt_of_le tailSmall (le_add_right goalCut queryCut))
      (lt_of_lt_of_le envSmall (le_add_right goalCut queryCut))
      law typed headKey
    obtain ⟨degree,atRank⟩ := KeyDegree.total head
    have wf := RankBoolean.formed (law.lower atRank)
    have point := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 head tail)) (box.2.2 _ _ _ row)
    exact (reading tail env wf typed point).mpr yes
  have excluded : ∀ key, bit batch key →
      ∀ c e, mark usedS c e → ¬ Key.Graph (num 0) e c key := by
    intro key added
    have safeAt : ResponsePrefixes.NoNegativeBelow h goalCut s key := by
      intro i body env point typed headKey
      exact safe actual p s u v large mask left right table key added i body env
        (lt_of_lt_of_le point (le_add_right goalCut queryCut)) typed headKey
    exact certificate.safeNegativeKey sources right safeAt (ranked key added).1
  obtain ⟨c,e,i,body,rank,point,typed,marked,used,shape,atRank,higher,lower⟩ :=
    (certificate.retarget sources).batchHigherPositive persistent bounded
      ranked chosenIn batchBound catalog.valid signs checked oldReading own excluded
  have sourceMark : mark u c e := (certificate.usedPositive used).2.2
  exact ⟨c,e,i,body,rank,point,typed,
    positive.keeps (lt_of_lt_of_le point room) sourceMark,
    used,shape,atRank,higher,lower⟩

#print axioms batchFirstCut
end Pinned
#print axioms Certificate.safeNegativeKey
end LTF.RULES.RankTail.FiniteRefutation
