import LTF.UG1.IncludeDefs
import LTF.UG1.Fixed
import LTF.UG1.FixedHere
import LTF.UG1.ContextNames

/-! Give the short bound names of numerals and naturality distinct
coordinates on each nested path. The final alpha conversion checks
all names against the original raw sentence in both structures. -/

namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open LTF.U1.Geometry (restricted)
open LTF.UG1.Limit (fresh)
open LTF.UG1.Fixed (Rel)
set_option maxRecDepth 32768

private def lookup (i : Nat) : List (Nat × Nat) → Nat
  | [] => i
  | (a,b)::xs => if i = a then b else lookup i xs

private def normalize (ρ : List (Nat × Nat)) (n : Nat) : Formula → Formula
  | eq i j => eq (lookup i ρ) (lookup j ρ)
  | mem i j => mem (lookup i ρ) (lookup j ρ)
  | neg p => neg (normalize ρ n p)
  | imp p q => imp (normalize ρ n p) (normalize ρ n q)
  | all i p => all n (normalize ((i,n)::ρ) (n+1) p)

private def sentence := normalize [] 102 (raw 100 101)
private def hypothesis := ((Fixed.context.change 3 84).change 4 85).change 5 86
def graphs := conj (query 86 60 62) (query 86 61 63)
def readings := iff (Rel (raw 60 61) 84) (Rel (raw 62 63) 85)
private def trial := imp hypothesis (imp graphs readings)
private def general := all 3 (all 4 (all 5 (all 31 (all 32 (all 41 (all 42
  (Fixed.target sentence)))))))
private def expected := all 84 (all 85 (all 86 (all 60 (all 61 (all 62 (all 63 trial))))))

open Fixed (syntaxOK negOK arrOK quantOK)
private abbrev passes (xs : List Nat) (p : Formula) := syntaxOK xs p = true

private theorem byImp {xs : List Nat} {p q : Formula} (x : passes xs p) (y : passes xs q)
    (c : arrOK xs p q = true) : passes xs (imp p q) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨x,y⟩,c⟩

private theorem byAll {xs : List Nat} (i : Nat) {p : Formula} (x : passes (i::xs) p)
    (c : quantOK xs i p = true) : passes xs (all i p) :=
  Bool.and_eq_true_iff.mpr ⟨x,c⟩

private theorem byConj {xs : List Nat} {p q : Formula} (x : passes xs p) (y : passes xs q)
    (c : (negOK xs q && arrOK xs p (neg q) && negOK xs (imp p (neg q))) = true) :
    passes xs (conj p q) := by
  have u := Bool.and_eq_true_iff.mp c
  have v := Bool.and_eq_true_iff.mp u.1
  have t : passes xs (neg q) := Bool.and_eq_true_iff.mpr ⟨y,v.1⟩
  exact Bool.and_eq_true_iff.mpr ⟨byImp x t v.2,u.2⟩

private theorem byEx {xs : List Nat} (i : Nat) {p : Formula} (x : passes (i::xs) p)
    (c : (negOK (i::xs) p && quantOK xs i (neg p) && negOK xs (all i (neg p))) = true) :
    passes xs (ex i p) := by
  have u := Bool.and_eq_true_iff.mp c
  have v := Bool.and_eq_true_iff.mp u.1
  have t : passes (i::xs) (neg p) := Bool.and_eq_true_iff.mpr ⟨x,v.1⟩
  exact Bool.and_eq_true_iff.mpr ⟨byAll i t v.2,u.2⟩

/- The two Tarski clauses account for most of the sentence. Check the
domain condition, tuple guard, and each of the five syntax constructors
in separate theorems to bound peak kernel reduction. Their composition
must have the exact original syntax by definitional equality. -/
private def first : Formula → Formula
  | neg (imp p (neg _)) => p
  | p => p
private def second : Formula → Formula
  | neg (imp _ (neg q)) => q
  | p => p
private def guard : Formula → Formula
  | all _ (imp p _) => p
  | p => p
private def rows : Formula → Formula
  | all _ (imp _ q) => q
  | q => q

private def xs := [105,104,103,102,100,101]
private def ρ := [(105,105),(104,104),(103,103),(102,102)]
private def lowSat := normalize ρ 106 (truth 100 104)
private def highSat := normalize ρ 106 (truth 101 105)

section

private theorem lowBound : passes xs (first lowSat) := by
  decide +kernel
private theorem lowGuard : passes (106::xs) (guard (second lowSat)) := by
  decide +kernel
private theorem lowEq : passes (106::xs) (first (rows (second lowSat))) := by
  decide +kernel
private theorem lowMem : passes (106::xs) (first (second (rows (second lowSat)))) := by
  decide +kernel
private theorem lowNeg : passes (106::xs) (first (second (second (rows (second lowSat))))) := by
  decide +kernel
private theorem lowImp : passes (106::xs) (first (second (second (second (rows (second lowSat)))))) := by
  decide +kernel
private theorem lowAll : passes (106::xs) (second (second (second (second (rows (second lowSat)))))) := by
  decide +kernel

private theorem lowOK : passes xs lowSat := by
  have a := byConj lowImp lowAll (by decide +kernel)
  have b := byConj lowNeg a (by decide +kernel)
  have c := byConj lowMem b (by decide +kernel)
  have d := byConj lowEq c (by decide +kernel)
  have t := byImp lowGuard d (by decide +kernel)
  have u := byAll 106 t (by decide +kernel)
  exact byConj lowBound u (by decide +kernel)

private theorem highBound : passes xs (first highSat) := by
  decide +kernel
private theorem highGuard : passes (106::xs) (guard (second highSat)) := by
  decide +kernel
private theorem highEq : passes (106::xs) (first (rows (second highSat))) := by
  decide +kernel
private theorem highMem : passes (106::xs) (first (second (rows (second highSat)))) := by
  decide +kernel
private theorem highNeg : passes (106::xs) (first (second (second (rows (second highSat))))) := by
  decide +kernel
private theorem highImp : passes (106::xs) (first (second (second (second (rows (second highSat)))))) := by
  decide +kernel
private theorem highAll : passes (106::xs) (second (second (second (second (rows (second highSat)))))) := by
  decide +kernel

private theorem highOK : passes xs highSat := by
  have a := byConj highImp highAll (by decide +kernel)
  have b := byConj highNeg a (by decide +kernel)
  have c := byConj highMem b (by decide +kernel)
  have d := byConj highEq c (by decide +kernel)
  have t := byImp highGuard d (by decide +kernel)
  have u := byAll 106 t (by decide +kernel)
  exact byConj highBound u (by decide +kernel)

private theorem natOK : passes [102,100,101] (normalize [(102,102)] 103 natTest) := by
  decide +kernel
private theorem langOK : passes xs (normalize ρ 106 lang) := by
  decide +kernel
private theorem agreeOK : passes xs (normalize ρ 106 (agree 100)) := by
  decide +kernel
private theorem evidenceOK : passes xs (normalize ρ 106 (evidence 100 101)) := by
  have a := byConj highOK agreeOK (by decide +kernel)
  have b := byConj lowOK a (by decide +kernel)
  exact byConj langOK b (by decide +kernel)

private def normEvidence := normalize ρ 106 (evidence 100 101)
private def bind105 := ex 105 normEvidence
private def bind104 := ex 104 bind105
private def bind103 := ex 103 bind104
private def normNatural := normalize [(102,102)] 103 natTest
private def rawBody := imp normNatural bind103

private theorem bind105Names :
    (negOK xs normEvidence && quantOK [104,103,102,100,101] 105 (neg normEvidence) &&
      negOK [104,103,102,100,101] (all 105 (neg normEvidence))) = true := by
  decide +kernel

private theorem bind105Proof : passes [104,103,102,100,101] bind105 :=
  byEx 105 evidenceOK bind105Names

private theorem bind104Names :
    (negOK [104,103,102,100,101] bind105 &&
      quantOK [103,102,100,101] 104 (neg bind105) &&
      negOK [103,102,100,101] (all 104 (neg bind105))) = true := by
  decide +kernel

private theorem bind104Proof : passes [103,102,100,101] bind104 :=
  byEx 104 bind105Proof bind104Names

private theorem bind103Names :
    (negOK [103,102,100,101] bind104 &&
      quantOK [102,100,101] 103 (neg bind104) &&
      negOK [102,100,101] (all 103 (neg bind104))) = true := by
  decide +kernel

private theorem bind103Proof : passes [102,100,101] bind103 :=
  byEx 103 bind104Proof bind103Names

private theorem rawBodyNames : arrOK [102,100,101] normNatural bind103 = true := by
  decide +kernel

private theorem rawBodyProof : passes [102,100,101] rawBody :=
  byImp natOK bind103Proof rawBodyNames

private theorem outerNames : quantOK [100,101] 102 rawBody = true := by
  decide +kernel

private theorem outerProof : passes [100,101] (all 102 rawBody) :=
  byAll 102 rawBodyProof outerNames

private theorem sentenceShape : sentence = all 102 rawBody := rfl

private theorem syntaxProof : passes [100,101] sentence :=
  sentenceShape.symm ▸ outerProof

private theorem admissible : Fixed.check [100,101] sentence = true := by
  unfold Fixed.check
  exact Bool.and_eq_true_iff.mpr ⟨syntaxProof,by decide +kernel⟩

end

private def checked : Tree general :=
  .generalize _ (.generalize _ (.generalize _ (.generalize _ (.generalize _
    (.generalize _ (.generalize _ (Fixed.move sentence admissible)))))))

private def updateName (r : Nat → Nat) (i j x : Nat) := if x = i then j else r x

private def oldNames := updateName (updateName (updateName (updateName
  (updateName (updateName (updateName id 3 256) 4 257) 5 258) 31 259) 32 260) 41 261) 42 262
private def newNames := updateName (updateName (updateName (updateName
  (updateName (updateName (updateName id 84 256) 85 257) 86 258) 60 259) 61 260) 62 261) 63 262

private theorem congrFormula (f : Formula → Formula → Formula)
    {p q r s : Formula} (a : p = q) (b : r = s) : f p r = f q s := by
  cases a
  cases b
  rfl

private def sourceReading := ((Rel sentence 3).change 100 31).change 101 32
private def targetReading := ((Rel sentence 4).change 100 41).change 101 42

private theorem hypothesisNames :
    FastAlpha.norm 263 oldNames Fixed.context = FastAlpha.norm 263 newNames hypothesis :=
  ContextNames.includeContext

private theorem graphNames :
    FastAlpha.norm 263 oldNames Coordinate.graphs = FastAlpha.norm 263 newNames graphs := by
  decide +kernel

private def sourcePart (p : Formula) := ((Rel p 3).change 100 31).change 101 32
private def targetPart (p : Formula) := ((Rel p 4).change 100 41).change 101 42

private def oldArity := updateName oldNames 102 263
private def newArity := updateName newNames 102 263
private def oldLanguage := updateName oldArity 103 264
private def newLanguage := updateName newArity 103 264
private def oldLeftTruth := updateName oldLanguage 104 265
private def newLeftTruth := updateName newLanguage 104 265
private def oldBothTruth := updateName oldLeftTruth 105 266
private def newBothTruth := updateName newLeftTruth 105 266
private def oldAssignment := updateName oldBothTruth 106 267
private def newAssignment := updateName newBothTruth 106 267

private theorem sourceLowBoundNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (first lowSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (first (truth 60 104)) 84) := by
  decide +kernel

private theorem sourceLowGuardNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (guard (second lowSat))) =
      FastAlpha.norm 268 newAssignment (Rel (guard (second (truth 60 104))) 84) := by
  decide +kernel

private theorem sourceLowEqNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (rows (second lowSat)))) =
      FastAlpha.norm 268 newAssignment (Rel (first (rows (second (truth 60 104)))) 84) := by
  decide +kernel

private theorem sourceLowMemNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (rows (second lowSat))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (rows (second (truth 60 104))))) 84) := by
  decide +kernel

private theorem sourceLowNegNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (second (rows (second lowSat)))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (rows (second (truth 60 104)))))) 84) := by
  decide +kernel

private theorem sourceLowImpNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (second (second (rows (second lowSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (second (rows (second (truth 60 104))))))) 84) := by
  decide +kernel

private theorem sourceLowAllNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (second (second (second (second (rows (second lowSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (second (second (second (second (rows (second (truth 60 104))))))) 84) := by
  decide +kernel

private theorem sourceLowClausesNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (rows (second lowSat))) =
      FastAlpha.norm 268 newAssignment (Rel (rows (second (truth 60 104))) 84) :=
  congrFormula conj sourceLowEqNames (congrFormula conj sourceLowMemNames
    (congrFormula conj sourceLowNegNames
      (congrFormula conj sourceLowImpNames sourceLowAllNames)))

private theorem sourceLowRowsNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (second lowSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (second (truth 60 104)) 84) :=
  congrArg (fun p => all 267 (imp (mem 267 256) p))
    (congrFormula imp sourceLowGuardNames sourceLowClausesNames)

private theorem sourceLowNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart lowSat) =
      FastAlpha.norm 267 newBothTruth (Rel (truth 60 104) 84) :=
  congrFormula conj sourceLowBoundNames sourceLowRowsNames

private theorem sourceHighBoundNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (first highSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (first (truth 61 105)) 84) := by
  decide +kernel

private theorem sourceHighGuardNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (guard (second highSat))) =
      FastAlpha.norm 268 newAssignment (Rel (guard (second (truth 61 105))) 84) := by
  decide +kernel

private theorem sourceHighEqNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (rows (second highSat)))) =
      FastAlpha.norm 268 newAssignment (Rel (first (rows (second (truth 61 105)))) 84) := by
  decide +kernel

private theorem sourceHighMemNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (rows (second highSat))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (rows (second (truth 61 105))))) 84) := by
  decide +kernel

private theorem sourceHighNegNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (second (rows (second highSat)))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (rows (second (truth 61 105)))))) 84) := by
  decide +kernel

private theorem sourceHighImpNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (first (second (second (second (rows (second highSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (second (rows (second (truth 61 105))))))) 84) := by
  decide +kernel

private theorem sourceHighAllNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (second (second (second (second (rows (second highSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (second (second (second (second (rows (second (truth 61 105))))))) 84) := by
  decide +kernel

private theorem sourceHighClausesNames :
    FastAlpha.norm 268 oldAssignment (sourcePart (rows (second highSat))) =
      FastAlpha.norm 268 newAssignment (Rel (rows (second (truth 61 105))) 84) :=
  congrFormula conj sourceHighEqNames (congrFormula conj sourceHighMemNames
    (congrFormula conj sourceHighNegNames
      (congrFormula conj sourceHighImpNames sourceHighAllNames)))

private theorem sourceHighRowsNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (second highSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (second (truth 61 105)) 84) :=
  congrArg (fun p => all 267 (imp (mem 267 256) p))
    (congrFormula imp sourceHighGuardNames sourceHighClausesNames)

private theorem sourceHighNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart highSat) =
      FastAlpha.norm 267 newBothTruth (Rel (truth 61 105) 84) :=
  congrFormula conj sourceHighBoundNames sourceHighRowsNames

private theorem targetLowBoundNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (first lowSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (first (truth 62 104)) 85) := by
  decide +kernel

private theorem targetLowGuardNames :
    FastAlpha.norm 268 oldAssignment (targetPart (guard (second lowSat))) =
      FastAlpha.norm 268 newAssignment (Rel (guard (second (truth 62 104))) 85) := by
  decide +kernel

private theorem targetLowEqNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (rows (second lowSat)))) =
      FastAlpha.norm 268 newAssignment (Rel (first (rows (second (truth 62 104)))) 85) := by
  decide +kernel

private theorem targetLowMemNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (rows (second lowSat))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (rows (second (truth 62 104))))) 85) := by
  decide +kernel

private theorem targetLowNegNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (second (rows (second lowSat)))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (rows (second (truth 62 104)))))) 85) := by
  decide +kernel

private theorem targetLowImpNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (second (second (rows (second lowSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (second (rows (second (truth 62 104))))))) 85) := by
  decide +kernel

private theorem targetLowAllNames :
    FastAlpha.norm 268 oldAssignment (targetPart (second (second (second (second (rows (second lowSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (second (second (second (second (rows (second (truth 62 104))))))) 85) := by
  decide +kernel

private theorem targetLowClausesNames :
    FastAlpha.norm 268 oldAssignment (targetPart (rows (second lowSat))) =
      FastAlpha.norm 268 newAssignment (Rel (rows (second (truth 62 104))) 85) :=
  congrFormula conj targetLowEqNames (congrFormula conj targetLowMemNames
    (congrFormula conj targetLowNegNames
      (congrFormula conj targetLowImpNames targetLowAllNames)))

private theorem targetLowRowsNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (second lowSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (second (truth 62 104)) 85) :=
  congrArg (fun p => all 267 (imp (mem 267 257) p))
    (congrFormula imp targetLowGuardNames targetLowClausesNames)

private theorem targetLowNames :
    FastAlpha.norm 267 oldBothTruth (targetPart lowSat) =
      FastAlpha.norm 267 newBothTruth (Rel (truth 62 104) 85) :=
  congrFormula conj targetLowBoundNames targetLowRowsNames

private theorem targetHighBoundNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (first highSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (first (truth 63 105)) 85) := by
  decide +kernel

private theorem targetHighGuardNames :
    FastAlpha.norm 268 oldAssignment (targetPart (guard (second highSat))) =
      FastAlpha.norm 268 newAssignment (Rel (guard (second (truth 63 105))) 85) := by
  decide +kernel

private theorem targetHighEqNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (rows (second highSat)))) =
      FastAlpha.norm 268 newAssignment (Rel (first (rows (second (truth 63 105)))) 85) := by
  decide +kernel

private theorem targetHighMemNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (rows (second highSat))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (rows (second (truth 63 105))))) 85) := by
  decide +kernel

private theorem targetHighNegNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (second (rows (second highSat)))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (rows (second (truth 63 105)))))) 85) := by
  decide +kernel

private theorem targetHighImpNames :
    FastAlpha.norm 268 oldAssignment (targetPart (first (second (second (second (rows (second highSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (first (second (second (second (rows (second (truth 63 105))))))) 85) := by
  decide +kernel

private theorem targetHighAllNames :
    FastAlpha.norm 268 oldAssignment (targetPart (second (second (second (second (rows (second highSat))))))) =
      FastAlpha.norm 268 newAssignment (Rel (second (second (second (second (rows (second (truth 63 105))))))) 85) := by
  decide +kernel

private theorem targetHighClausesNames :
    FastAlpha.norm 268 oldAssignment (targetPart (rows (second highSat))) =
      FastAlpha.norm 268 newAssignment (Rel (rows (second (truth 63 105))) 85) :=
  congrFormula conj targetHighEqNames (congrFormula conj targetHighMemNames
    (congrFormula conj targetHighNegNames
      (congrFormula conj targetHighImpNames targetHighAllNames)))

private theorem targetHighRowsNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (second highSat)) =
      FastAlpha.norm 267 newBothTruth (Rel (second (truth 63 105)) 85) :=
  congrArg (fun p => all 267 (imp (mem 267 257) p))
    (congrFormula imp targetHighGuardNames targetHighClausesNames)

private theorem targetHighNames :
    FastAlpha.norm 267 oldBothTruth (targetPart highSat) =
      FastAlpha.norm 267 newBothTruth (Rel (truth 63 105) 85) :=
  congrFormula conj targetHighBoundNames targetHighRowsNames

private theorem sourceNaturalNames :
    FastAlpha.norm 264 oldArity (sourcePart normNatural) =
      FastAlpha.norm 264 newArity (Rel natTest 84) := by
  decide +kernel

private theorem sourceLanguageNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (normalize ρ 106 lang)) =
      FastAlpha.norm 267 newBothTruth (Rel lang 84) := by
  decide +kernel

private theorem sourceAgreementNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart (normalize ρ 106 (agree 100))) =
      FastAlpha.norm 267 newBothTruth (Rel (agree 60) 84) := by
  decide +kernel

private theorem sourceEvidenceNames :
    FastAlpha.norm 267 oldBothTruth (sourcePart normEvidence) =
      FastAlpha.norm 267 newBothTruth (Rel (evidence 60 61) 84) :=
  congrFormula conj sourceLanguageNames
    (congrFormula conj sourceLowNames
      (congrFormula conj sourceHighNames sourceAgreementNames))

private theorem sourceBind105Names :
    FastAlpha.norm 266 oldLeftTruth (sourcePart bind105) =
      FastAlpha.norm 266 newLeftTruth (Rel (ex 105 (evidence 60 61)) 84) :=
  congrArg (fun p => neg (all 266 (imp (mem 266 256) (neg p))))
    sourceEvidenceNames

private theorem sourceBind104Names :
    FastAlpha.norm 265 oldLanguage (sourcePart bind104) =
      FastAlpha.norm 265 newLanguage (Rel (ex 104 (ex 105 (evidence 60 61))) 84) :=
  congrArg (fun p => neg (all 265 (imp (mem 265 256) (neg p))))
    sourceBind105Names

private theorem sourceBind103Names :
    FastAlpha.norm 264 oldArity (sourcePart bind103) =
      FastAlpha.norm 264 newArity (Rel (ex 103 (ex 104 (ex 105 (evidence 60 61)))) 84) :=
  congrArg (fun p => neg (all 264 (imp (mem 264 256) (neg p))))
    sourceBind104Names

private theorem sourceRawBodyNames :
    FastAlpha.norm 264 oldArity (sourcePart rawBody) =
      FastAlpha.norm 264 newArity
        (Rel (imp natTest (ex 103 (ex 104 (ex 105 (evidence 60 61))))) 84) :=
  congrFormula imp sourceNaturalNames sourceBind103Names

private theorem sourceNames :
    FastAlpha.norm 263 oldNames sourceReading =
      FastAlpha.norm 263 newNames (Rel (raw 60 61) 84) := by
  change FastAlpha.norm 263 oldNames (sourcePart sentence) =
    FastAlpha.norm 263 newNames (Rel (raw 60 61) 84)
  rw [sentenceShape]
  exact congrArg (fun p => all 263 (imp (mem 263 256) p)) sourceRawBodyNames

private theorem targetNaturalNames :
    FastAlpha.norm 264 oldArity (targetPart normNatural) =
      FastAlpha.norm 264 newArity (Rel natTest 85) := by
  decide +kernel

private theorem targetLanguageNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (normalize ρ 106 lang)) =
      FastAlpha.norm 267 newBothTruth (Rel lang 85) := by
  decide +kernel

private theorem targetAgreementNames :
    FastAlpha.norm 267 oldBothTruth (targetPart (normalize ρ 106 (agree 100))) =
      FastAlpha.norm 267 newBothTruth (Rel (agree 62) 85) := by
  decide +kernel

private theorem targetEvidenceNames :
    FastAlpha.norm 267 oldBothTruth (targetPart normEvidence) =
      FastAlpha.norm 267 newBothTruth (Rel (evidence 62 63) 85) :=
  congrFormula conj targetLanguageNames
    (congrFormula conj targetLowNames
      (congrFormula conj targetHighNames targetAgreementNames))

private theorem targetBind105Names :
    FastAlpha.norm 266 oldLeftTruth (targetPart bind105) =
      FastAlpha.norm 266 newLeftTruth (Rel (ex 105 (evidence 62 63)) 85) :=
  congrArg (fun p => neg (all 266 (imp (mem 266 257) (neg p))))
    targetEvidenceNames

private theorem targetBind104Names :
    FastAlpha.norm 265 oldLanguage (targetPart bind104) =
      FastAlpha.norm 265 newLanguage (Rel (ex 104 (ex 105 (evidence 62 63))) 85) :=
  congrArg (fun p => neg (all 265 (imp (mem 265 257) (neg p))))
    targetBind105Names

private theorem targetBind103Names :
    FastAlpha.norm 264 oldArity (targetPart bind103) =
      FastAlpha.norm 264 newArity (Rel (ex 103 (ex 104 (ex 105 (evidence 62 63)))) 85) :=
  congrArg (fun p => neg (all 264 (imp (mem 264 257) (neg p))))
    targetBind104Names

private theorem targetRawBodyNames :
    FastAlpha.norm 264 oldArity (targetPart rawBody) =
      FastAlpha.norm 264 newArity
        (Rel (imp natTest (ex 103 (ex 104 (ex 105 (evidence 62 63))))) 85) :=
  congrFormula imp targetNaturalNames targetBind103Names

private theorem targetNames :
    FastAlpha.norm 263 oldNames targetReading =
      FastAlpha.norm 263 newNames (Rel (raw 62 63) 85) := by
  change FastAlpha.norm 263 oldNames (targetPart sentence) =
    FastAlpha.norm 263 newNames (Rel (raw 62 63) 85)
  rw [sentenceShape]
  exact congrArg (fun p => all 263 (imp (mem 263 257) p)) targetRawBodyNames

private theorem bodyNames :
    FastAlpha.norm 263 oldNames (Fixed.target sentence) =
      FastAlpha.norm 263 newNames trial :=
  congrFormula Formula.imp hypothesisNames
    (congrFormula Formula.imp graphNames (congrFormula Formula.iff sourceNames targetNames))

private def boundPrefix (p : Formula) :=
  all 256 (all 257 (all 258 (all 259 (all 260 (all 261 (all 262 p))))))

private theorem normalizedNames :
    FastAlpha.norm 256 id general = FastAlpha.norm 256 id expected := by
  change boundPrefix (FastAlpha.norm 263 oldNames (Fixed.target sentence)) =
    boundPrefix (FastAlpha.norm 263 newNames trial)
  exact congrArg boundPrefix bodyNames

private theorem generalBound : general.bound ≤ 256 := by decide +kernel
private theorem expectedBound : expected.bound ≤ 256 := by decide +kernel

private theorem selectedNames : FastAlpha.agrees 256 general expected :=
  ⟨generalBound,expectedBound,normalizedNames⟩

private def renamed : Tree expected :=
  (FastAlpha.convert 256 general expected selectedNames).mp checked

private def selected : Tree trial := by
  have d : Seq [] expected := ⟨renamed⟩
  exact d.spec.spec.spec.spec.spec.spec.spec.proof

def transport : Rule restricted (imp graphs readings) := by
  have k : Seq [restricted] hypothesis := ⟨Fixed.contextHere⟩
  exact ((Seq.mp.liftTree selected).mp k).intro.proof

end LTF.UG1.Include
