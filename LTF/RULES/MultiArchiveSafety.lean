import LTF.RULES.MultiArchiveReading
import LTF.RULES.KeyArchiveSafety

/-! Archive safety concerns every admitted source with the same
actual value key. It yields genuine old-support completions. A head's
actual body-forward property excludes all such old negative aliases. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h e archive out root chosen r c f key p s : M}

def NoNegative (h archive : M) :=
  ∀ key, Image archive key → ∀ c f, WF c →
    Assignment.Admissible (names h) f → Key.Graph (num 0) f c key →
      ¬ Free.Negative (names h) (chart selector) c f

theorem noNegativeDefined (h : M) : Definable (NoNegative h) := by
  unfold Definable NoNegative
  apply dp_all
  apply dp_imp
  · exact app₂ imageDefined (dt_var 1) (dt_var 0)
  apply dp_all
  apply dp_all
  apply dp_imp
  · exact app₁ NormImages.wfDefined (dt_var 1)
  apply dp_imp
  · exact SelfInner.admittedDef (dt_const h) (dt_var 0)
  apply dp_imp
  · exact app₄ Key.defGraph (dt_const (num 0)) (dt_var 0) (dt_var 1) (dt_var 2)
  exact dp_not (DistCode.negativeDef selector (dt_const h) (dt_var 1) (dt_var 0))

theorem emptySafe (h : M) : NoNegative h (num 0 : M) := by
  rintro key ⟨c,e,hit,_,_⟩
  exact (not_lt_zero _ (Names.bit_lt hit)).elim

theorem Update.safe (update : Update archive r root e out)
    (origin : Key.Graph (num 0) e root chosen)
    (old : NoNegative h archive)
    (newSafe : ∀ c f, WF c → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f c chosen → ¬ Free.Negative (names h) (chart selector) c f) :
    NoNegative h out := by
  intro key image c f wf admitted graph
  rcases update.imageCases origin image with previous | equal
  · exact old key previous c f wf admitted graph
  · exact newSafe c f wf admitted (equal ▸ graph)

/-- Every original support is interpreted by the same global archive
reading. The source formula codes need not be archived or bounded by
any archive cutoff. -/
theorem completeSource (safe : NoNegative h archive)
    (live : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) f) (n : M) :
    ∃ w, Free.Compatible p s n f w ∧
      ∀ c key, lt c n → WF c → Key.Graph (num 0) f c key →
        (bit w c ↔ Truth h archive key) := by
  obtain ⟨bound,low⟩ := CodeMap.bounded (Key.defined (num 0) f)
    (Key.morphism (num 0) f) n
  obtain ⟨v,vt⟩ := BooleanValue.complete (terminalDefined h archive) bound
  have asserted (c key : M) (small : lt c n) (wf : WF c) (leaf : Free.Leaf c)
      (graph : Key.Graph (num 0) f c key) :
      (mark p c f → bit v key) ∧ (mark s c f → ¬ bit v key) := by
    have read : bit v key ↔ Terminal h archive key :=
      (vt.read (low c key small graph)).trans (truthLeaf (Key.leaf graph leaf))
    constructor
    · intro hit
      have positive := live.positive (Free.byPositive hit)
      exact read.mpr (.inl ⟨c,f,wf,admitted,graph,positive⟩)
    · intro hit yes
      have negative := live.negative (Free.byNegative hit)
      rcases read.mp yes with origin | image
      · exact OldKeyReading.negativeLeaf wf admitted graph leaf negative
          ((OldKeyReading.truthLeaf (Key.leaf graph leaf)).mpr origin)
      · exact safe key image c f wf admitted graph negative
  obtain ⟨w,compatible,reads⟩ := CodeMap.pullFamily
    (Key.defined (num 0) f) NormImages.wfDefined (Key.morphism (num 0) f)
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => live.leaf hit) (fun _ _ yes no => live.separate yes no)
    (fun c key small _ graph => low c key small graph) vt.1 asserted
  exact ⟨w,compatible,fun c key small wf graph =>
    (reads c key small wf graph).trans (vt.read (low c key small graph))⟩

theorem signs (safe : NoNegative h archive)
    (wf : WF c) (admitted : Assignment.Admissible (names h) f)
    (graph : Key.Graph (num 0) f c key) :
    (Free.Positive (names h) (chart selector) c f → Truth h archive key) ∧
    (Free.Negative (names h) (chart selector) c f → ¬ Truth h archive key) := by
  constructor
  · intro yes
    obtain ⟨p,s,live,forced⟩ := Stable.positiveIff.mp yes
    obtain ⟨w,compatible,reads⟩ := completeSource safe live admitted (S c)
    exact (reads c key (lt_succ_self c) wf graph).mp ((forced w compatible).mpr trivial)
  · intro no yes
    obtain ⟨p,s,live,forced⟩ := Stable.negativeIff.mp no
    obtain ⟨w,compatible,reads⟩ := completeSource safe live admitted (S c)
    exact (forced w compatible).mp ((reads c key (lt_succ_self c) wf graph).mpr yes)

/-- A source may be stored at any assignment. The same definable
key predicate is used for every stored head and every body update. -/
theorem safeFromForward {P : M → Prop}
    (denials : ∀ d f key, WF d → Assignment.Admissible (names h) f →
      Key.Graph (num 0) f d key → Free.Negative (names h) (chart selector) d f →
        ¬ P key)
    (shape : ∀ c e, mark archive c e → ∃ j a, WF a ∧ c = atom 4 j a)
    (forward : ∀ j a e, mark archive (atom 4 j a) e → WF a →
      ∀ z, names h z → ∀ f, Assignment.Change e j z f →
        ∃ key, Key.Graph (num 0) f a key ∧ P key) :
    NoNegative h archive := by
  rintro key ⟨c,e,hit,_,origin⟩ source g wf admitted other
  obtain ⟨j,a,formed,rfl⟩ := shape c e hit
  exact KeyArchive.excludeUniversal denials formed origin
    (forward j a e hit formed) wf admitted other

#print axioms noNegativeDefined
#print axioms Update.safe
#print axioms completeSource
#print axioms signs
#print axioms safeFromForward
end LTF.RULES.MultiArchive
