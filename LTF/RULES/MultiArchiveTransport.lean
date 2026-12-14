import LTF.RULES.MultiArchiveCandidate
import LTF.RULES.KeyPaddingBatch

/-! Recode an archive through actual equal value keys. This transports
a proved archive candidate, not an arbitrary recursive mask. Fresh
least-update padding is one concrete finite recoding. -/
namespace LTF.RULES.MultiArchive
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h archive out c e f key cut nextCut j z : M}

def SameImage (archive out : M) :=
  ∀ key, Image archive key ↔ Image out key

theorem SameImage.truth (same : SameImage archive out) :
    Truth h archive key ↔ Truth h out key := by
  have equal : Terminal h archive = Terminal h out := by
    funext key
    exact propext (or_congr Iff.rfl (same key))
  change BooleanValue.Truth (Terminal h archive) key ↔
    BooleanValue.Truth (Terminal h out) key
  rw [equal]

theorem SameImage.read (same : SameImage archive out) :
    Read h archive c e ↔ Read h out c e := by
  constructor
  · rintro ⟨key,graph,yes⟩
    exact ⟨key,graph,same.truth.mp yes⟩
  · rintro ⟨key,graph,yes⟩
    exact ⟨key,graph,same.truth.mpr yes⟩

theorem SameImage.safe (same : SameImage archive out) (safe : NoNegative h archive) :
    NoNegative h out :=
  fun key image c e wf admitted graph => safe key ((same key).mpr image) c e wf admitted graph

theorem SameImage.forward (same : SameImage archive out)
    (safe : NoNegative h archive) (forward : Forward h archive) :
    Forward h out := by
  intro j a e hit wf z domain f step
  obtain ⟨key,graph⟩ := Key.total e (atom 4 j a) (num 0)
  have leaf : Free.Leaf (atom 4 j a) := ⟨j,a,.inr (.inr rfl)⟩
  have image : Image archive key :=
    (same key).mpr ⟨atom 4 j a,e,hit,RawTree.wfAllIntro j wf,graph⟩
  have source : Read h archive (atom 4 j a) e :=
    ⟨key,graph,(truthLeaf (Key.leaf graph leaf)).mpr (.inr image)⟩
  exact same.read.mp (universal safe forward wf source domain step)

theorem Candidate.transport (source : Candidate h cut archive)
    (heads : Heads nextCut out) (same : SameImage archive out) :
    Candidate h nextCut out :=
  ⟨heads,same.safe source.2.1,same.forward source.2.1 source.2.2⟩

private theorem formedDefined :
    Definable₂ (fun c (_ : M) => WF c) := by
  unfold Definable₂
  exact app₁ NormImages.wfDefined (dt_var 0)

/-- Padding changes the stored assignments through actual least
updates. Every original key is preserved in both directions. No
transfer of an unproved Mask property is used. -/
theorem padding (candidate : Candidate h cut archive) (fresh : le archive j) (z : M) :
    ∃ out, KeyPadding.Image (fun c (_ : M) => WF c) archive j z out ∧
      SameImage archive out ∧ Candidate h out out := by
  obtain ⟨out,image⟩ := KeyPadding.image formedDefined archive j z
  have absent (c e : M) (hit : mark archive c e) (wf : WF c) :
      LTF.LA2.Checker.Absent j c := by
    have low : lt c archive := lt_trans (fst_lt_pair c e) (Names.bit_lt hit)
    exact RawTree.freshAbove wf (.inl (lt_of_lt_of_le low fresh))
  have same : SameImage archive out := by
    intro key
    constructor
    · rintro ⟨c,e,hit,wf,graph⟩
      obtain ⟨f,next,stored⟩ := image.forward hit wf
      exact ⟨c,f,stored,wf,
        (KeyReading.graphFresh wf (absent c e hit wf) next.1).mp graph⟩
    · rintro ⟨c,f,hit,wf,graph⟩
      obtain ⟨e,old,formed,next⟩ := (image c f).mp hit
      exact ⟨c,e,old,formed,
        (KeyReading.graphFresh formed (absent c e old formed) next.1).mpr graph⟩
  have heads : Heads out out := by
    intro c f hit
    obtain ⟨e,old,_,_⟩ := (image c f).mp hit
    exact ⟨Names.bit_lt hit,(candidate.1 c e old).2⟩
  exact ⟨out,image,same,candidate.transport heads same⟩

#print axioms SameImage.read
#print axioms SameImage.forward
#print axioms Candidate.transport
#print axioms padding
end LTF.RULES.MultiArchive
