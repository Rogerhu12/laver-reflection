import LTF.RULES.KeyTruthRules
import LTF.RULES.PartialBound

/-! A single finite value-key table reads every well-formed support
entry across all admissible assignments. Source pairs are bounded internally;
the output bound is obtained from the actual graph, not guessed
from the magnitudes of the free values. -/
namespace LTF.RULES.KeySupport
open LTF.A.Model LTF.H6
open Choice (chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s : M}

def Image (u z d : M) :=
  ∃ a e, z = pair a e ∧ Key.Graph u e a d

theorem imageDefined (u : M) : Definable₂ (Image u) := by
  unfold Definable₂ Image
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply dp_eq
    · apply dt_var
    · apply dt_pair <;> apply dt_var
  · apply app₄ Key.defGraph
    · apply dt_const
    · apply dt_var
    · apply dt_var
    · apply dt_var

theorem imageUnique {u z d c : M}
    (left : Image u z d) (right : Image u z c) : d = c := by
  obtain ⟨a,e,eq,l⟩ := left
  obtain ⟨b,f,other,r⟩ := right
  obtain ⟨rfl,rfl⟩ := pair_inj (eq.symm.trans other)
  exact Key.unique l r

theorem bound (p s : M) :
    ∃ k, ∀ a e d, (mark p a e ∨ mark s a e) →
      Key.Graph (num 0) e a d → lt d k := by
  obtain ⟨k,all⟩ := CodeMap.partialBounded (imageDefined (num 0))
    (fun l r => imageUnique l r) (add p s)
  refine ⟨k,?_⟩
  intro a e d hit graph
  have low : lt (pair a e) (add p s) := by
    rcases hit with yes | no
    · exact lt_of_lt_of_le (Names.bit_lt yes) (le_add_right p s)
    · exact lt_of_lt_of_le (Names.bit_lt no) (le_add_left p s)
  exact all (pair a e) d low ⟨a,e,rfl,graph⟩

def Reads (p s k t : M) :=
  ∀ a e d, WF a → Assignment.Admissible (names h) e →
    Key.Graph (num 0) e a d →
      (mark p a e → lt d k ∧ bit t d) ∧
      (mark s a e → lt d k ∧ ¬ bit t d)

theorem assemble (prefixTable p s : M)
    (positive : ∀ a e, WF a → Assignment.Admissible (names h) e →
      mark p a e → SelfInner.Positive (names h) (chart selector) a e)
    (negative : ∀ a e, WF a → Assignment.Admissible (names h) e →
      mark s a e → SelfInner.Negative (names h) (chart selector) a e) :
    ∃ k t, le prefixTable k ∧
      BooleanValue.Table (KeyTruth.Origin h (num 0) (num 0)) k t ∧
      Reads (h := h) p s k t := by
  obtain ⟨old,bounded⟩ := bound p s
  let k := add old prefixTable
  have sourceBound (a e d : M) (hit : mark p a e ∨ mark s a e)
      (graph : Key.Graph (num 0) e a d) : lt d k :=
    lt_of_lt_of_le (bounded a e d hit graph) (le_add_right old prefixTable)
  obtain ⟨t,table⟩ := BooleanValue.complete
    (KeyTruth.originDef h (num 0) (num 0)) k
  refine ⟨k,t,le_add_left old prefixTable,table,?_⟩
  intro a e d wf admitted graph
  constructor
  · intro hit
    have low := sourceBound a e d (.inl hit) graph
    exact ⟨low,(table.read low).mpr
      (KeyTruth.positive wf admitted (Key.Inside.zero (num 0) e) graph
        (positive a e wf admitted hit))⟩
  · intro hit
    have low := sourceBound a e d (.inr hit) graph
    exact ⟨low,fun yes =>
      KeyTruth.negative wf admitted (Key.Inside.zero (num 0) e) graph
        (negative a e wf admitted hit) ((table.read low).mp yes)⟩

theorem persistent (live : SelfInner.Live (names h) (chart selector) p s)
    (prefixTable : M) :
    ∃ k t, le prefixTable k ∧
      BooleanValue.Table (KeyTruth.Origin h (num 0) (num 0)) k t ∧
      Reads (h := h) p s k t :=
  assemble prefixTable p s
    (fun _ _ _ _ hit => live.positive (SelfInner.byPositive hit))
    (fun _ _ _ _ hit => live.negative (SelfInner.byNegative hit))

theorem original (live : Stable.Live (names h) (chart selector) p s)
    (prefixTable : M) :
    ∃ k t, le prefixTable k ∧
      BooleanValue.Table (KeyTruth.Origin h (num 0) (num 0)) k t ∧
      Reads (h := h) p s k t :=
  persistent (SelfInner.fromLive live) prefixTable

#print axioms bound
#print axioms assemble
#print axioms persistent
#print axioms original
end LTF.RULES.KeySupport
