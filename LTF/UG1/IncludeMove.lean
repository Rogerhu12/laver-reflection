import LTF.TRACE.NormalizationCompose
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

private theorem normalize_eq_norm (p : Formula)
    (ρ : List (Nat × Nat)) (n : Nat) :
    normalize ρ n p = FastAlpha.norm n (fun i => lookup i ρ) p := by
  induction p generalizing ρ n with
  | eq i j | mem i j => rfl
  | neg p ih => exact congrArg Formula.neg (ih ρ n)
  | imp p q ih jh =>
    change Formula.imp (normalize ρ n p) (normalize ρ n q) =
      Formula.imp (FastAlpha.norm n (fun i => lookup i ρ) p)
        (FastAlpha.norm n (fun i => lookup i ρ) q)
    rw [ih ρ n, jh ρ n]
  | all i p ih =>
    change Formula.all n (normalize ((i,n)::ρ) (n+1) p) =
      Formula.all n (FastAlpha.norm (n+1)
        (fun j => if j = i then n else lookup j ρ) p)
    exact congrArg (Formula.all n) (ih ((i,n)::ρ) (n+1))

private def freeNames (xs : List Nat) : Formula → Bool
  | eq i j | mem i j => decide (i ∈ xs) && decide (j ∈ xs)
  | neg p => freeNames xs p
  | imp p q => freeNames xs p && freeNames xs q
  | all i p => freeNames (i::xs) p

private theorem freeNames_sound (p : Formula) (xs : List Nat)
    (h : freeNames xs p = true) :
    ∀ i, p.occurs i = true → i ∈ xs := by
  induction p generalizing xs with
  | eq j k | mem j k =>
    intro i hi
    have hs : j ∈ xs ∧ k ∈ xs := by simpa [freeNames] using h
    have he : i = j ∨ i = k := by simpa [Formula.occurs] using hi
    rcases he with rfl | rfl
    · exact hs.1
    · exact hs.2
  | neg p ih => exact ih xs h
  | imp p q ih jh =>
    intro i hi
    have hs : freeNames xs p = true ∧ freeNames xs q = true :=
      Bool.and_eq_true_iff.mp h
    have he : p.occurs i = true ∨ q.occurs i = true := by
      simpa [Formula.occurs] using hi
    exact he.elim (ih xs hs.1 i) (jh xs hs.2 i)
  | all j p ih =>
    intro i hi
    have he : i ≠ j ∧ p.occurs i = true := by
      simpa [Formula.occurs] using hi
    exact (List.mem_cons.mp (ih (j::xs) h i he.2)).resolve_left he.1

private theorem rawNames : freeNames [100,101] (raw 100 101) = true := by
  decide +kernel

private theorem rawSupport :
    ∀ i, (raw 100 101).occurs i = true → i = 100 ∨ i = 101 := by
  intro i hi
  have h := freeNames_sound (raw 100 101) [100,101] rawNames i hi
  rcases List.mem_cons.mp h with h0 | h1
  · exact Or.inl h0
  · rcases List.mem_cons.mp h1 with h1 | h2
    · exact Or.inr h1
    · cases h2

private theorem rawBelow :
    ∀ i, (raw 100 101).occurs i = true → i < 102 := by
  intro i hi
  rcases rawSupport i hi with rfl | rfl <;> decide

private theorem sentenceNorm :
    sentence = FastAlpha.norm 102 id (raw 100 101) :=
  normalize_eq_norm (raw 100 101) [] 102

private def replaceNames (ρ : Nat → Nat) (x y i : Nat) :=
  if i = x then ρ y else ρ i

private def atPair (ρ : Nat → Nat) (x y : Nat) : Nat → Nat :=
  replaceNames (replaceNames ρ 101 y) 100 x

private theorem normChanges (p : Formula) (n : Nat) (ρ : Nat → Nat)
    (x y : Nat) (hx : p.allowed 100 x = true)
    (hy : (p.change 100 x).allowed 101 y = true) :
    FastAlpha.norm n ρ ((p.change 100 x).change 101 y) =
      FastAlpha.norm n (atPair ρ x y) p :=
  (FastAlpha.norm_change (p.change 100 x) n ρ 101 y hy).trans
    (FastAlpha.norm_change p n (replaceNames ρ 101 y) 100 x hx)

private theorem readingAvoid (v z : Nat) (hz : z < 102) :
    FastAlpha.avoidsBinder z (Rel sentence v) = true := by
  rw [FastAlpha.avoidsBinder_rel, sentenceNorm]
  exact FastAlpha.avoidsBinder_norm (raw 100 101) 102 z id hz

private theorem normalReading (n : Nat) (ρ : Nat → Nat) (v x y : Nat)
    (hv : v < 102) (hx : x < 102) (hy : y < 102) :
    FastAlpha.norm n ρ (((Rel sentence v).change 100 x).change 101 y) =
      Rel (FastAlpha.norm n (atPair ρ x y) (raw 100 101)) (atPair ρ x y v) := by
  have firstSafe : (Rel sentence v).allowed 100 x = true :=
    FastAlpha.allowed_of_avoidsBinder (Rel sentence v) 100 x (readingAvoid v x hx)
  have secondSafe : ((Rel sentence v).change 100 x).allowed 101 y = true := by
    apply FastAlpha.allowed_of_avoidsBinder
    rw [FastAlpha.avoidsBinder_change]
    exact readingAvoid v y hy
  calc
    FastAlpha.norm n ρ (((Rel sentence v).change 100 x).change 101 y) =
        FastAlpha.norm n (atPair ρ x y) (Rel sentence v) :=
      normChanges (Rel sentence v) n ρ x y firstSafe secondSafe
    _ = Rel (FastAlpha.norm n (atPair ρ x y) (raw 100 101)) (atPair ρ x y v) := by
      rw [sentenceNorm]
      exact FastAlpha.norm_rel_norm (raw 100 101) 102 n id (atPair ρ x y) v hv rawBelow

private theorem rawSafe60 : FastAlpha.avoidsBinder 60 (raw 100 101) = true := by
  decide +kernel
private theorem rawSafe61 : FastAlpha.avoidsBinder 61 (raw 100 101) = true := by
  decide +kernel
private theorem rawSafe62 : FastAlpha.avoidsBinder 62 (raw 100 101) = true := by
  decide +kernel
private theorem rawSafe63 : FastAlpha.avoidsBinder 63 (raw 100 101) = true := by
  decide +kernel
private theorem rawSafe84 : FastAlpha.avoidsBinder 84 (raw 100 101) = true := by
  decide +kernel
private theorem rawSafe85 : FastAlpha.avoidsBinder 85 (raw 100 101) = true := by
  decide +kernel

private theorem sourceRawChange :
    ((raw 100 101).change 100 60).change 101 61 = raw 60 61 := by
  decide +kernel

private theorem targetRawChange :
    ((raw 100 101).change 100 62).change 101 63 = raw 62 63 := by
  decide +kernel

private theorem literalReading (n : Nat) (ρ : Nat → Nat) (v x y : Nat)
    (hv : FastAlpha.avoidsBinder v (raw 100 101) = true)
    (hx : FastAlpha.avoidsBinder x (raw 100 101) = true)
    (hy : FastAlpha.avoidsBinder y (raw 100 101) = true)
    (hxy : ((raw 100 101).change 100 x).change 101 y = raw x y) :
    FastAlpha.norm n ρ (Rel (raw x y) v) =
      Rel (FastAlpha.norm n (atPair ρ x y) (raw 100 101)) (ρ v) := by
  have domainSafe : FastAlpha.avoidsBinder v (raw x y) = true := by
    rw [← hxy, FastAlpha.avoidsBinder_change, FastAlpha.avoidsBinder_change]
    exact hv
  have firstSafe : (raw 100 101).allowed 100 x = true :=
    FastAlpha.allowed_of_avoidsBinder (raw 100 101) 100 x hx
  have secondSafe : ((raw 100 101).change 100 x).allowed 101 y = true := by
    apply FastAlpha.allowed_of_avoidsBinder
    rw [FastAlpha.avoidsBinder_change]
    exact hy
  have names : FastAlpha.norm n ρ (raw x y) =
      FastAlpha.norm n (atPair ρ x y) (raw 100 101) :=
    (congrArg (FastAlpha.norm n ρ) hxy.symm).trans
      (normChanges (raw 100 101) n ρ x y firstSafe secondSafe)
  exact (FastAlpha.norm_rel (raw x y) n ρ v domainSafe).trans
    (congrArg (fun p => Rel p (ρ v)) names)

private theorem sameRawNames (n : Nat) (ρ σ : Nat → Nat)
    (hx : ρ 100 = σ 100) (hy : ρ 101 = σ 101) :
    FastAlpha.norm n ρ (raw 100 101) =
      FastAlpha.norm n σ (raw 100 101) := by
  apply FastAlpha.norm_congr
  intro i hi
  rcases rawSupport i hi with rfl | rfl
  · exact hx
  · exact hy

private theorem sourceNames :
    FastAlpha.norm 263 oldNames sourceReading =
      FastAlpha.norm 263 newNames (Rel (raw 60 61) 84) := by
  have a : FastAlpha.norm 263 oldNames sourceReading =
      Rel (FastAlpha.norm 263 (atPair oldNames 31 32) (raw 100 101)) 256 :=
    normalReading 263 oldNames 3 31 32 (by decide) (by decide) (by decide)
  have b : FastAlpha.norm 263 newNames (Rel (raw 60 61) 84) =
      Rel (FastAlpha.norm 263 (atPair newNames 60 61) (raw 100 101)) 256 :=
    literalReading 263 newNames 84 60 61 rawSafe84 rawSafe60 rawSafe61 sourceRawChange
  have e : FastAlpha.norm 263 (atPair oldNames 31 32) (raw 100 101) =
      FastAlpha.norm 263 (atPair newNames 60 61) (raw 100 101) :=
    sameRawNames 263 (atPair oldNames 31 32) (atPair newNames 60 61)
      (by decide +kernel) (by decide +kernel)
  exact a.trans ((congrArg (fun p => Rel p 256) e).trans b.symm)

private theorem targetNames :
    FastAlpha.norm 263 oldNames targetReading =
      FastAlpha.norm 263 newNames (Rel (raw 62 63) 85) := by
  have a : FastAlpha.norm 263 oldNames targetReading =
      Rel (FastAlpha.norm 263 (atPair oldNames 41 42) (raw 100 101)) 257 :=
    normalReading 263 oldNames 4 41 42 (by decide) (by decide) (by decide)
  have b : FastAlpha.norm 263 newNames (Rel (raw 62 63) 85) =
      Rel (FastAlpha.norm 263 (atPair newNames 62 63) (raw 100 101)) 257 :=
    literalReading 263 newNames 85 62 63 rawSafe85 rawSafe62 rawSafe63 targetRawChange
  have e : FastAlpha.norm 263 (atPair oldNames 41 42) (raw 100 101) =
      FastAlpha.norm 263 (atPair newNames 62 63) (raw 100 101) :=
    sameRawNames 263 (atPair oldNames 41 42) (atPair newNames 62 63)
      (by decide +kernel) (by decide +kernel)
  exact a.trans ((congrArg (fun p => Rel p 257) e).trans b.symm)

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
