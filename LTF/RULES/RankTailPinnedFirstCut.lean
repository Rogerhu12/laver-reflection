import LTF.RULES.RankTailPinnedPrepared
import LTF.RULES.RankTailRefutationSafety

/-! Consume one actual pinned response for the first finite cut.
Its encoded old reading, own clauses and negative safety all come
from that same Mask and table; none is supplied independently. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d queryCut root rootEnv : M}

theorem firstCut
    (every : ∀ requested, ∃ table,
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph a d requested table)
    (box : Queries rows goalCut k queryCut)
    (catalog : FiniteCut.Catalogue goalCut rows)
    (keys : ∀ c e key, lt (pair c e) queryCut →
      Key.Graph (num 0) e c key → lt key keyCut)
    (inside : le k l) (history : ExtendibleTables.Prefix k old base)
    (room : le goalCut limit)
    (formed : WF root) (degree : Degree root q)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (selected : Truncate.Universal chosen) (chosenSmall : lt chosen keyCut) :
    ∃ c e i body rank,
      lt (pair c e) goalCut ∧ Assignment.Admissible (names h) e ∧
      mark a c e ∧ Used 0 graph c e ∧ c = atom 4 i body ∧
      Degree c rank ∧ lt q rank ∧ lt rank r := by
  obtain ⟨fresh,actual,p,s,u,v,large,above,goalRoom,windowRoom,pairRoom,
    mask,keep,left,right,table,atoms,matching,record,positive,negative,
    ready,safe⟩ := every (add goalCut queryCut)
  have certificate := Record.certificate record
  obtain ⟨usedP,usedS,_,_,sources⟩ := collectSources certificate
  have persistent := (cofinal every).usedRanked sources
  have usedFormed : ∀ c e, mark usedP c e ∨ mark usedS c e → WF c :=
    fun c e hit => persistent.live.formed hit
  have enough : le queryCut actual :=
    le_trans (le_add_left goalCut queryCut) large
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
  have own : ∀ head tail env, FiniteCut.At rows head tail env →
      Assignment.Admissible (names h) env →
      Key.Graph (num 0) env head chosen →
      Truncate.Read (Coded.Terminal z) tail env := by
    intro head tail env row typed chosenKey
    obtain ⟨headSmall,tailSmall,envSmall,law⟩ := (catalog head tail env).mp row
    have yes := ready head tail env
      (lt_of_lt_of_le headSmall (le_add_right goalCut queryCut))
      (lt_of_lt_of_le tailSmall (le_add_right goalCut queryCut))
      (lt_of_lt_of_le envSmall (le_add_right goalCut queryCut))
      law typed chosenKey
    obtain ⟨rank,atRank⟩ := KeyDegree.total head
    have wf := RankBoolean.formed (law.lower atRank)
    have point := MultiArchiveMax.pointSmall
      (.inl (Choice.rightSmall 3 head tail)) (box.2.2 _ _ _ row)
    exact (reading tail env wf typed point).mpr yes
  have safeAt : ResponsePrefixes.NoNegativeBelow h goalCut s chosen := by
    intro i body env point typed chosenKey
    exact safe i body env
      (lt_of_lt_of_le point (le_add_right goalCut queryCut)) typed chosenKey
  have excluded := certificate.safeNegative sources right safeAt selected
  obtain ⟨c,e,i,body,rank,point,typed,marked,used,shape,atRank,higher,lower⟩ :=
    (certificate.retarget sources).higherPositive persistent bounded
      formed degree origin selected chosenSmall catalog.valid
      signs checked oldReading own excluded
  have sourceMark : mark u c e := (certificate.usedPositive used).2.2
  exact ⟨c,e,i,body,rank,point,typed,
    positive.keeps (lt_of_lt_of_le point room) sourceMark,
    used,shape,atRank,higher,lower⟩

#print axioms firstCut
end LTF.RULES.RankTail.FiniteRefutation.Pinned
