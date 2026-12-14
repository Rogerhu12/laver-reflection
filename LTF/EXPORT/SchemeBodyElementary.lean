import LTF.EXPORT.SchemeBodyTruth
import LTF.EXPORT.SchemeBodyHeights

/-! The two truth clauses are used separately, at the source and
target levels. Both use the same language and the same arity. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LTF.B (Fm)

private def transport :=
  all 12 (imp (mem 12 6) (ex 13 (ex 14 (conj (entry 15 10 12 13)
    (conj (entry 15 11 12 14) (entry 15 5 13 14))))))

private def preserve :=
  all 12 (imp (mem 12 7) (iff (entry 13 8 12 10) (entry 13 9 12 11)))

private def agree (b : Bool) :=
  all 10 (imp (Truth.maps b 11 10 6 3)
    (ex 11 (conj (Truth.maps b 12 11 6 4) (conj transport preserve))))

private def agreement : Arrow (agree false) (agree true) :=
  under 10 (contraCov (Truth.mapStep 11 10 6 3 (by decide)).toSource
    (underEx 11 (both (Truth.mapStep 12 11 6 4 (by decide)).toTarget (same _))))

private def oldData :=
  ex 7 (ex 8 (ex 9 (conj Language.original (conj (Truth.original 3 8)
    (conj (Truth.original 4 9) (agree false))))))

private def newData :=
  ex 7 (ex 8 (ex 9 (conj Language.target (conj (Truth.target 3 8)
    (conj (Truth.target 4 9) (agree true))))))

private def dataStep : Arrow oldData newData :=
  underEx 7 (underEx 8 (underEx 9 (both Language.comparison
    (both (Truth.comparison 3 8) (both (Truth.comparison 4 9) agreement)))))

private theorem oldElement :
    OpenB.elementary = conj (Truth.maps false 6 5 3 4)
      (all 6 (imp (fromB (B.ArithGraph.natural (6 : Fin 7)).body) oldData)) := rfl

private def sourceLeft : Fm → Fm
  | .neg (.imp a (.neg _)) => a
  | p => p

private def sourceRight : Fm → Fm
  | .neg (.imp _ (.neg b)) => b
  | p => p

private def sourceOpen : Fm → Fm
  | .neg (.all _ (.neg a)) => a
  | p => p

private def sourcePremise : Fm → Fm
  | .all _ (.imp a _) => a
  | p => p

private def sourceConclusion : Fm → Fm
  | .all _ (.imp _ b) => b
  | p => p

private def sourceRelations :=
  sourceOpen (sourceOpen (sourceOpen
    (sourceConclusion (sourceRight (elementaryAt 6 5 3 4)))))

private theorem elementParts :
    fromB (elementaryAt 6 5 3 4) =
      conj (fromB (sourceLeft (elementaryAt 6 5 3 4)))
        (all 6 (imp (fromB (sourcePremise (sourceRight (elementaryAt 6 5 3 4))))
          (ex 7 (ex 8 (ex 9
            (conj (fromB (sourceLeft sourceRelations))
              (conj (fromB (sourceLeft (sourceRight sourceRelations)))
                (conj (fromB (sourceLeft (sourceRight (sourceRight sourceRelations))))
                  (fromB (sourceRight (sourceRight (sourceRight sourceRelations)))))))))))) := rfl

private theorem elementMap :
    fromB (sourceLeft (elementaryAt 6 5 3 4)) = Truth.maps true 6 5 3 4 := rfl

private theorem elementGuard :
    fromB (sourcePremise (sourceRight (elementaryAt 6 5 3 4))) = guard 6 7 := rfl

private theorem elementLanguage :
    fromB (sourceLeft sourceRelations) = Language.target := rfl

private theorem elementTruth :
    fromB (sourceLeft (sourceRight sourceRelations)) = Truth.target 3 8 := rfl

private theorem elementUpperTruth :
    fromB (sourceLeft (sourceRight (sourceRight sourceRelations))) = Truth.target 4 9 := rfl

private theorem elementAgreement :
    fromB (sourceRight (sourceRight (sourceRight sourceRelations))) = agree true := rfl

private theorem newElement :
    fromB (elementaryAt 6 5 3 4) = conj (Truth.maps true 6 5 3 4)
      (all 6 (imp (guard 6 7) newData)) := by
  rw [elementParts,elementMap,elementGuard,elementLanguage,
    elementTruth,elementUpperTruth,elementAgreement]
  rfl

def elementary : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4)) := by
  rw [oldElement,newElement]
  exact both (Truth.mapStep 6 5 3 4 (by decide)).toTarget
    (under 6 (contraCov natural6Back dataStep))


private def agreementBack : Arrow (agree true) (agree false) :=
  under 10 (contraCov (Truth.mapStep 11 10 6 3 (by decide)).toTarget
    (underEx 11 (both (Truth.mapStep 12 11 6 4 (by decide)).toSource (same _))))

private def dataBack : Arrow newData oldData :=
  underEx 7 (underEx 8 (underEx 9 (both Language.comparisonBack
    (both (Truth.comparisonBack 3 8) (both (Truth.comparisonBack 4 9) agreementBack)))))

def elementaryBack : Arrow (fromB (elementaryAt 6 5 3 4)) OpenB.elementary := by
  rw [oldElement,newElement]
  exact both (Truth.mapStep 6 5 3 4 (by decide)).toSource
    (under 6 (contraCov natural6 dataBack))

#print axioms elementaryBack

end LTF.EXPORT.SchemeBody
