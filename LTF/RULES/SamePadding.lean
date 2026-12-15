import LTF.RULES.PaddingSigns

/-! Several finite-support spellings of the same valuation can be
moved to one actual assignment. The common target is a least fresh
padding update. Different lookup valuations are not identified here.
All requested leaf signs are collected in one persistent support. -/
namespace LTF.RULES.SamePadding
open LTF.A.Model LTF.H6
open Diagonal (Lookup)
open Choice (Next chart)
open Tower (names selector)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h p s base f q r c e j z : M} {P : Prop}

def Eligible (base c e : M) := WF c ∧ Copy.Same e base

def Image (p base f out : M) :=
  ∀ c v, mark out c v ↔
    v = f ∧ ∃ e, mark p c e ∧ Eligible base c e

private theorem eligibleDefined (base : M) : Definable₂ (Eligible base) := by
  unfold Definable₂ Eligible Copy.Same
  apply dp_and
  · exact app₁ NormImages.wfDefined (dt_var 0)
  apply dp_all
  apply dp_all
  exact dp_iff
    (Assignment.dpLookup (dt_var 3) (dt_var 1) (dt_var 0))
    (Assignment.dpLookup (dt_const base) (dt_var 1) (dt_var 0))

/-- Same valuations give exactly the same set of candidate updated
codes, hence the same least target. -/
theorem commonNext (same : Copy.Same e base) (next : Next base j z f) :
    Next e j z f :=
  Copy.moveNext same next

private theorem toImage
    (padding : KeyPadding.Image (Eligible base) p j z q)
    (next : Next base j z f) : Image p base f q := by
  intro c v
  rw [padding]
  constructor
  · rintro ⟨e,hit,typed,step⟩
    exact ⟨Choice.nextUnique step (commonNext typed.2 next),e,hit,typed⟩
  · rintro ⟨rfl,e,hit,typed⟩
    exact ⟨e,hit,typed,commonNext typed.2 next⟩

private theorem imageLive
    (source : Stable.Live (names h) (chart selector) p s)
    (left : Image p base f q) (right : Image s base f r)
    (next : Next base j z f) (room : le (add p s) j)
    (positive : le (num 1) z) (nondefault : z ≠ num 1) :
    Stable.Live (names h) (chart selector) q r := by
  apply Stable.Finite.marked q r
  · intro c v hit
    rcases hit with hit | hit
    · obtain ⟨_,e,old,_⟩ := (left c v).mp hit
      exact source.leaf (.inl old)
    · obtain ⟨_,e,old,_⟩ := (right c v).mp hit
      exact source.leaf (.inr old)
  · intro c v hit
    obtain ⟨rfl,e,old,wf,same⟩ := (left c v).mp hit
    have bound : le p j := le_trans (le_add_right p s) room
    have code : lt c j :=
      lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt old)) bound
    have env : le e j :=
      le_trans (.inl (lt_trans (snd_lt_pair c e) (Names.bit_lt old))) bound
    have relation := PaddingOrder.initial env nondefault (commonNext same next).1
    exact (PaddingSigns.preserve (h := h) wf code positive relation).1
      (source.positive (Free.byPositive old))
  · intro c v hit
    obtain ⟨rfl,e,old,wf,same⟩ := (right c v).mp hit
    have bound : le s j := le_trans (le_add_left p s) room
    have code : lt c j :=
      lt_of_lt_of_le (lt_trans (fst_lt_pair c e) (Names.bit_lt old)) bound
    have env : le e j :=
      le_trans (.inl (lt_trans (snd_lt_pair c e) (Names.bit_lt old))) bound
    have relation := PaddingOrder.initial env nondefault (commonNext same next).1
    exact (PaddingSigns.preserve (h := h) wf code positive relation).2
      (source.negative (Free.byNegative old))

/-- An internally finite collection of original environments is
collapsed to the single admitted target f. Source signs are retained
only when the actual lookup valuation agrees with base. -/
theorem common
    (source : Stable.Live (names h) (chart selector) p s)
    (admitted : Assignment.Admissible (names h) base)
    (i z : M) (domain : names h z) (positive : le (num 1) z)
    (nondefault : z ≠ num 1) :
    ∃ j f q r, lt (add p s) j ∧ lt base j ∧ lt i j ∧
      Next base j z f ∧ Assignment.Admissible (names h) f ∧
      Image p base f q ∧ Image s base f r ∧
      Stable.Live (names h) (chart selector) q r := by
  let cut := add p s
  let j := S (add cut (add base i))
  have above : lt cut j :=
    lt_of_le_of_lt (le_add_right cut (add base i)) (lt_succ_self _)
  have baseSmall : lt base j :=
    lt_of_le_of_lt
      (le_trans (le_add_right base i) (le_add_left cut (add base i)))
      (lt_succ_self _)
  have binder : lt i j :=
    lt_of_le_of_lt
      (le_trans (le_add_left base i) (le_add_left cut (add base i)))
      (lt_succ_self _)
  obtain ⟨f,next⟩ := Choice.nextExists base j z
  obtain ⟨q,pos⟩ := KeyPadding.image (eligibleDefined base) p j z
  obtain ⟨r,neg⟩ := KeyPadding.image (eligibleDefined base) s j z
  have left := toImage pos next
  have right := toImage neg next
  exact ⟨j,f,q,r,above,baseSmall,binder,next,
    Assignment.preserves admitted domain next.1,left,right,
    imageLive source left right next (.inl above) positive nondefault⟩

private theorem identityDefined : Definable₂ (fun a d : M => a = d) := by
  unfold Definable₂
  exact dp_eq (dt_var 0) (dt_var 1)

private def identityMap : CodeMap.Morphism (fun a d : M => a = d) where
  total a := ⟨a,rfl⟩
  unique left right := left.symm.trans right
  negative h := ⟨_,h.symm,rfl⟩
  implication h := ⟨_,_,h.symm,rfl,rfl⟩

/-- Every original forcing at an eligible source assignment is read
at the same target f. The original support may also have other rows. -/
theorem forces
    (source : Stable.Live (names h) (chart selector) p s)
    (left : Image p base f q) (right : Image s base f r)
    (formed : WF c) (same : Copy.Same e base)
    (forced : Free.Forces p s c e P) : Free.Forces q r c f P := by
  intro t table
  obtain ⟨w,original,reads⟩ := CodeMap.pullFamily
    (R := fun a d : M => a = d) (F := WF)
    identityDefined NormImages.wfDefined identityMap
    (fun _ wf => NormImages.wfNeg wf) (fun _ _ wf => NormImages.wfImp wf)
    (fun _ hit => source.leaf hit)
    (fun _ _ yes no => source.separate yes no)
    (fun _ _ low _ eq => eq ▸ low) table.1
    (fun a d low wf _ eq => by
      subst d
      exact ⟨fun hit => (table.2 a low).1
          ((left a f).mpr ⟨rfl,e,hit,wf,same⟩),
        fun hit => (table.2 a low).2
          ((right a f).mpr ⟨rfl,e,hit,wf,same⟩)⟩)
  exact (reads c c (lt_succ_self c) formed rfl).symm.trans (forced w original)

#print axioms commonNext
#print axioms common
#print axioms forces
end LTF.RULES.SamePadding
