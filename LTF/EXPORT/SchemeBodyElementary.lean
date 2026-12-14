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

open LaverReflection (N inc T)
open LTF.EXPORT.SchemeCode

private def languageRead (n l i : Nat) :=
  conj (Language.generated true i n l)
    (all i (imp (Language.generated true (i+1) n i)
      (all (i+1) (imp (mem (i+1) l) (mem (i+1) i)))))

private theorem readLanguage (n l i : T) :
    fromB ((Reify.syntaxKit.lang (n := n) (l := l) () () i).val) =
      languageRead (read (n 0)) (read (l 0)) (read (i 0)) := rfl

private def truthAtom (i r : Nat) (rel : Formula) :=
  iff (entry (i+4) r (i+3) i)
    (ex (i+4) (ex (i+5) (conj (entry (i+6) i (i+1) (i+4))
      (conj (entry (i+6) i (i+2) (i+5)) rel))))

private def truthAgree (i : Nat) :=
  all (i+5) (all (i+6)
    (imp (conj (neg (eq (i+1) (i+5))) (entry (i+7) i (i+5) (i+6)))
      (entry (i+7) (i+4) (i+5) (i+6))))

private def truthValue (n v r i : Nat) :=
  all (i+4) (imp (conj (Truth.maps true (i+5) (i+4) n v) (truthAgree i))
    (entry (i+5) r (i+2) (i+4)))

private def truthClauses (n v l r i : Nat) :=
  conj (Language.doubleRule true 0 (i+1) n n
      (truthAtom i r (eq (i+4) (i+5))))
    (conj (Language.doubleRule true 1 (i+1) n n
        (truthAtom i r (mem (i+4) (i+5))))
      (conj (Language.singleRule true (i+1) l
          (iff (entry (i+3) r (i+2) i) (neg (entry (i+3) r (i+1) i))))
        (conj (Language.doubleRule true 3 (i+1) l l
            (iff (entry (i+4) r (i+3) i)
              (imp (entry (i+4) r (i+1) i) (entry (i+4) r (i+2) i))))
          (Language.doubleRule true 4 (i+1) n l
            (iff (entry (i+4) r (i+3) i) (truthValue n v r i))))))

private def truthSupport (n v l r i : Nat) :=
  all i (imp (mem i r) (ex (i+1)
    (conj (mem (i+1) l) (ex (i+2)
      (conj (Truth.maps true (i+3) (i+2) n v)
        (ordered (i+3) i (i+1) (i+2)))))))

private def truthRead (n v l r i : Nat) :=
  conj (truthSupport n v l r i)
    (all i (imp (Truth.maps true (i+1) i n v) (truthClauses n v l r i)))

private theorem readTruth (n v l r i : T) :
    fromB ((Reify.syntaxKit.satLang (n := n) (v := v) (l := l) (r := r)
      () () () () i).val) =
      truthRead (read (n 0)) (read (v 0)) (read (l 0)) (read (r 0))
        (read (i 0)) := rfl

private theorem elementLanguageSyntax :
    sourceLeft sourceRelations =
      (Reify.syntaxKit.lang (n := N 6) (l := inc (N 6)) () ()
        (inc (inc (inc (inc (N 6)))))).val := rfl

private theorem elementTruthSyntax :
    sourceLeft (sourceRight sourceRelations) =
      (Reify.syntaxKit.satLang (n := N 6) (v := N 3) (l := inc (N 6))
        (r := inc (inc (N 6))) () () () ()
        (inc (inc (inc (inc (N 6)))))).val := rfl

private theorem elementUpperTruthSyntax :
    sourceLeft (sourceRight (sourceRight sourceRelations)) =
      (Reify.syntaxKit.satLang (n := N 6) (v := N 4) (l := inc (N 6))
        (r := inc (inc (inc (N 6)))) () () () ()
        (inc (inc (inc (inc (N 6)))))).val := rfl

private theorem elementLanguage :
    fromB (sourceLeft sourceRelations) = Language.target := by
  change fromB (sourceLeft sourceRelations) =
    fromB ((Reify.syntaxKit.lang (n := N 6) (l := N 7) () () (N 10)).val)
  rw [elementLanguageSyntax,readLanguage,readLanguage]
  rfl

private theorem elementTruth :
    fromB (sourceLeft (sourceRight sourceRelations)) = Truth.target 3 8 := by
  change fromB (sourceLeft (sourceRight sourceRelations)) =
    fromB ((Reify.syntaxKit.satLang (n := N 6) (v := N 3) (l := N 7)
      (r := N 8) () () () () (N 10)).val)
  rw [elementTruthSyntax,readTruth,readTruth]
  rfl

private theorem elementUpperTruth :
    fromB (sourceLeft (sourceRight (sourceRight sourceRelations))) = Truth.target 4 9 := by
  change fromB (sourceLeft (sourceRight (sourceRight sourceRelations))) =
    fromB ((Reify.syntaxKit.satLang (n := N 6) (v := N 4) (l := N 7)
      (r := N 9) () () () () (N 10)).val)
  rw [elementUpperTruthSyntax,readTruth,readTruth]
  rfl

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
