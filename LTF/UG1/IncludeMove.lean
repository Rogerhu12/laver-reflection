import LTF.UG1.IncludeDefs
import LTF.UG1.Fixed
import LTF.UG1.FixedHere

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

private def sourceReading := ((Rel sentence 3).change 100 31).change 101 32
private def targetReading := ((Rel sentence 4).change 100 41).change 101 42

private theorem hypothesisNames :
    FastAlpha.norm 263 oldNames Fixed.context = FastAlpha.norm 263 newNames hypothesis := by
  decide +kernel

private theorem graphNames :
    FastAlpha.norm 263 oldNames Coordinate.graphs = FastAlpha.norm 263 newNames graphs := by
  decide +kernel

private theorem sourceNames :
    FastAlpha.norm 263 oldNames sourceReading =
      FastAlpha.norm 263 newNames (Rel (raw 60 61) 84) := by
  decide +kernel

private theorem targetNames :
    FastAlpha.norm 263 oldNames targetReading =
      FastAlpha.norm 263 newNames (Rel (raw 62 63) 85) := by
  decide +kernel

private theorem bodyNames :
    FastAlpha.norm 263 oldNames (Fixed.target sentence) =
      FastAlpha.norm 263 newNames trial :=
  congrArg₂ Formula.imp hypothesisNames
    (congrArg₂ Formula.imp graphNames (congrArg₂ Formula.iff sourceNames targetNames))

private def prefix (p : Formula) :=
  all 256 (all 257 (all 258 (all 259 (all 260 (all 261 (all 262 p))))))

private theorem normalizedNames :
    FastAlpha.norm 256 id general = FastAlpha.norm 256 id expected := by
  change prefix (FastAlpha.norm 263 oldNames (Fixed.target sentence)) =
    prefix (FastAlpha.norm 263 newNames trial)
  exact congrArg prefix bodyNames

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
