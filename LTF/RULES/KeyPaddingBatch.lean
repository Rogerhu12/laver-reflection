import LTF.RULES.KeyPadding
import LTF.RULES.PartialBound

/-! Exact internally finite recoding of a support by least padding
updates. The image specification records its original source; this
module makes no claim that a recoded support is a semantic Mask. -/
namespace LTF.RULES.KeyPadding
open LTF.A.Model LTF.H6
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop} {h p s j z q r c e f : M}

theorem nextDefined (j z : M) : Definable₂ (fun e f => Next e j z f) := by
  unfold Definable₂ Next Assignment.Change
  repeat' first
    | apply Assignment.dpLookup
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem nextBound (j z cut : M) :
    ∃ k, ∀ e f, lt e cut → Next e j z f → lt f k :=
  CodeMap.partialBounded (nextDefined j z) (fun left right => Choice.nextUnique left right) cut

def Image (F : M → M → Prop) (p j z q : M) :=
  ∀ c f, mark q c f ↔ ∃ e, mark p c e ∧ F c e ∧ Next e j z f

theorem image (defined : Definable₂ F) (p j z : M) :
    ∃ q, Image F p j z q := by
  obtain ⟨k,bound⟩ := nextBound j z p
  let P := fun w => ∃ c e f, w = pair c f ∧ mark p c e ∧ F c e ∧ Next e j z f
  have dp : Definable P := by
    unfold Definable P
    apply dp_ex
    apply dp_ex
    apply dp_ex
    apply dp_and
    · apply dp_eq
      · apply dt_var
      · apply dt_pair <;> apply dt_var
    apply dp_and
    · apply dp_mark
      · apply dt_const
      · apply dt_var
      · apply dt_var
    apply dp_and
    · apply app₂ defined <;> apply dt_var
    apply app₂ (nextDefined j z) <;> apply dt_var
  obtain ⟨q,spec,_⟩ := Names.code_of dp (pair p k) (by
    rintro w ⟨c,e,f,rfl,hit,_,next⟩
    have source := Names.bit_lt hit
    have lowC := lt_trans (fst_lt_pair c e) source
    have lowE := lt_trans (snd_lt_pair c e) source
    exact pair_lt_pair lowC (bound e f lowE next))
  refine ⟨q,?_⟩
  intro c f
  change bit q (pair c f) ↔ _
  rw [spec]
  constructor
  · rintro ⟨a,e,b,eq,hit,typed,next⟩
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨e,hit,typed,next⟩
  · rintro ⟨e,hit,typed,next⟩
    exact ⟨c,e,f,rfl,hit,typed,next⟩

theorem Image.forward (image : Image F p j z q)
    (hit : mark p c e) (typed : F c e) :
    ∃ f, Next e j z f ∧ mark q c f := by
  obtain ⟨f,next⟩ := Choice.nextExists e j z
  exact ⟨f,next,(image c f).mpr ⟨e,hit,typed,next⟩⟩

def Eligible (h c e : M) :=
  WF c ∧ Assignment.Admissible (names h) e

theorem eligibleDefined (h : M) : Definable₂ (Eligible h) := by
  unfold Definable₂ Eligible
  apply dp_and
  · apply app₁ NormImages.wfDefined <;> apply dt_var
  apply SelfInner.admittedDef
  · apply dt_const
  · apply dt_var

def Preserves (h p j z q : M) :=
  ∀ c f, mark q c f →
    ∃ e, mark p c e ∧ WF c ∧ Assignment.Admissible (names h) e ∧
      Next e j z f ∧ Assignment.Admissible (names h) f ∧
      (∀ d, Key.Graph (num 0) e c d ↔ Key.Graph (num 0) f c d) ∧
      ∀ i body, chart selector i body f z

theorem preserves (image : Image (Eligible h) p j z q)
    (fresh : le p j) (domain : names h z) : Preserves h p j z q := by
  intro c f hit
  obtain ⟨e,old,⟨wf,admitted⟩,next⟩ := (image c f).mp hit
  have lowC : lt c p := lt_trans (fst_lt_pair c e) (Names.bit_lt old)
  have absent := RawTree.freshAbove wf (.inl (lt_of_lt_of_le lowC fresh))
  exact ⟨e,old,wf,admitted,next,Assignment.preserves admitted domain next.1,
    fun _ => KeyReading.graphFresh wf absent next.1,
    fun i body => Tower.available i body f j z next.1.1⟩

/-- Both signs use one fresh name and the same least-update map.
Only the actual admitted, well-formed source entries are included. -/
theorem batch (h p s i z : M) (domain : names h z) :
    ∃ j q r, lt (add p s) j ∧ lt i j ∧
      Image (Eligible h) p j z q ∧ Image (Eligible h) s j z r ∧
      Preserves h p j z q ∧ Preserves h s j z r := by
  let cut := add p s
  let j := S (add cut i)
  have above : lt cut j := lt_of_le_of_lt (le_add_right cut i) (lt_succ_self _)
  have binder : lt i j := lt_of_le_of_lt (le_add_left cut i) (lt_succ_self _)
  obtain ⟨q,positive⟩ := image (eligibleDefined h) p j z
  obtain ⟨r,negative⟩ := image (eligibleDefined h) s j z
  exact ⟨j,q,r,above,binder,positive,negative,
    preserves positive (le_trans (le_add_right p s) (.inl above)) domain,
    preserves negative (le_trans (le_add_left p s) (.inl above)) domain⟩

theorem retained {i x v : M} (different : i ≠ j)
    (padding : Next e j z f) (update : Assignment.Change f i x v) :
    Diagonal.Lookup v j z :=
  update.2 j (Ne.symm different) z padding.1.1

theorem selectorAfter {i x v : M} (different : i ≠ j)
    (padding : Next e j z f) (update : Assignment.Change f i x v)
    (binder body : M) : chart selector binder body v z :=
  Tower.available binder body v j z (retained different padding update)

#print axioms image
#print axioms batch
#print axioms selectorAfter
end LTF.RULES.KeyPadding
