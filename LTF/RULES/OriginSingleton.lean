import LTF.H6.Segments
import LTF.RULES.SubstFailure

/-! The original segment prior cannot manufacture a proof of a smaller
formula. A headed segment of a singleton host is the singleton itself.
Consequently the actual one-line substitution failure has no earlier
checked segment. This does not refute Origin: the independent
Time.localCtx assumptions are deliberately retained below. -/
namespace LTF.RULES.OriginSingleton
open Laver.Arith
open LTF.A.Model LTF.B.HeadCheck LTF.H6
open LTF.I.References
open LTF.F.Internal
variable {M : Type} [Ops M] [IsPA M]
variable {head index suffix code conclusion : M}

theorem drops (given : Drops (pair head (num 0)) index suffix) :
    suffix = pair head (num 0) ∨ suffix = num 0 := by
  have graph := drops_def (pair head (num 0))
  have result : ∀ value, Drops (pair head (num 0)) index value →
      value = pair head (num 0) ∨ value = num 0 := by
    apply induction_on index
      (show Definable (fun j => ∀ value,
        Drops (pair head (num 0)) j value →
        value = pair head (num 0) ∨ value = num 0) from by definable)
    · intro value atZero
      exact .inl (drops_zero.mp atZero)
    · intro j before value atNext
      obtain ⟨entry,_,_,_,_,previous⟩ := drops_pair.mp atNext
      rcases before _ previous with same | empty
      · exact .inr (pair_inj same).2
      · exact (nonzero entry value empty).elim
  exact result suffix given

theorem cutBelow {source target : M} (cut : Cut source target) :
    le target source := by
  obtain ⟨width,tail,_,equal⟩ := cut
  rw [equal]
  exact le_add_right _ _

theorem cutEmpty {target : M} (cut : Cut (num 0) target) :
    target = num 0 :=
  le_antisymm (cutBelow cut) (zero_le target)

theorem cutHead {entry tail : M}
    (cut : Cut (pair head (num 0)) (pair entry tail)) :
    pair entry tail = pair head (num 0) := by
  obtain ⟨rest,equal,smaller⟩ := cut.peel
  have parts := pair_inj equal
  have restZero : rest = num 0 := parts.2.symm
  have tailZero : tail = num 0 := cutEmpty (restZero ▸ smaller)
  rw [tailZero,← parts.1]

theorem checkedHeaded (checked : Checked code conclusion) :
    ∃ entry tail, code = pair entry tail := by
  have headed := LTF.B.HeadCheck.checkedHead
    (ext code (ext conclusion Fin.elim0)) (.var 0) (.var 1) checked
  cases headed <;> exact ⟨_,_,rfl⟩

theorem checkedSegment
    (segment : Segment (pair head (num 0)) code)
    (checked : Checked code conclusion) :
    code = pair head (num 0) := by
  obtain ⟨entry,tail,rfl⟩ := checkedHeaded checked
  obtain ⟨i,rest,previous,cut⟩ := segment
  rcases drops previous with same | empty
  · exact cutHead (same ▸ cut)
  · exact (nonzero entry tail (cutEmpty (empty ▸ cut))).elim

theorem noEarlier (smaller : lt code (pair head (num 0)))
    (segment : Segment (pair head (num 0)) code) :
    ¬ Checked code conclusion := by
  intro checked
  have equal := checkedSegment segment checked
  exact lt_irrefl _ (equal ▸ smaller)

/-- All smaller segment obligations are vacuous, for any proposed
reading, not just for the fixed original Free reading. -/
theorem segmentPrior (ρ : Fin 6 → M) (entry : M) (reading : Form 7)
    (host : ρ 3 = pair entry (num 0)) :
    sat (ext (pair entry (num 0)) ρ)
      (Code.below (segmentValid reading)) := by
  apply (I.Lines.below_iff ρ _ _).mpr
  intro smaller below
  apply (satSegment ρ smaller reading).mpr
  intro member result checked
  rw [host] at member
  exact (noEarlier below member checked).elim

theorem suffixPrior (ρ : Fin 6 → M) (entry : M) (reading : Form 7)
    (host : ρ 3 = pair entry (num 0)) :
    sat (ext (pair entry (num 0)) ρ)
      (Code.below (I.Lines.valid reading)) := by
  apply (I.Lines.below_iff ρ _ _).mpr
  intro smaller below
  intro isSuffix result checked
  obtain ⟨i,atSuffix⟩ := (sat_ex ..).mp isSuffix
  have member : Segment (ρ 3) smaller :=
    Segment.suffix ((sat_suffix ..).mp atSuffix)
  have accepted : Checked smaller result :=
    (I.Lines.prf (ext result (ext smaller ρ)) (.var 1) (.var 0)).mp checked
  rw [host] at member
  exact (noEarlier below member accepted).elim

/-- On this host, both induction priors add no constraint. The original
trial context is exactly the remaining requirement, not discarded. -/
theorem contextAtSingleton (ρ : Fin 6 → M) (entry : M)
    (host : ρ 3 = pair entry (num 0)) :
    SatCtx (ext (pair entry (num 0)) ρ) Pieces.ctx ↔
      SatCtx ρ (Time.localCtx r.plan) := by
  change SatCtx (ext (pair entry (num 0)) ρ)
    (Code.below (segmentValid truth) ::
      Code.below (I.Lines.valid truth) ::
        raiseCtx (Time.localCtx r.plan)) ↔ _
  constructor
  · intro context
    apply (raise_iff _).mp
    intro formula present
    exact context formula (.tail _ (.tail _ present))
  · intro context
    exact (((raise_iff _).mpr context).cons
      (suffixPrior ρ entry truth host)).cons
        (segmentPrior ρ entry truth host)

theorem substitutionShape :
    (num (B.tapeCode SubstFailure.tape) : M) =
      pair (num (B.Line.code
        ⟨SubstFailure.sentence,.ax (.subst 6 7 (SubstFailure.subject 6))⟩))
        (num 0) := by
  exact numCons _ _

theorem substitutionChecked :
    Checked (num (B.tapeCode SubstFailure.tape) : M)
      (num SubstFailure.sentence.code) :=
  (I.Lines.prf Fin.elim0
    (.num (B.tapeCode SubstFailure.tape)) (.num SubstFailure.sentence.code)).mp
      (sound SubstFailure.oneLine Fin.elim0)

/-- A genuine checked bad line, with no smaller checked segment of its
own host. Its possible occurrence in Time.localCtx is not asserted. -/
theorem actualNoDescent :
    Checked (num (B.tapeCode SubstFailure.tape) : M)
      (num SubstFailure.sentence.code) ∧
    ¬ Pieces.Good (num SubstFailure.sentence.code : M) ∧
    ∀ smaller result : M, lt smaller (num (B.tapeCode SubstFailure.tape)) →
      Segment (num (B.tapeCode SubstFailure.tape)) smaller →
      ¬ Checked smaller result := by
  refine ⟨substitutionChecked (M := M),SubstFailure.actual (M := M),?_⟩
  intro smaller result below member
  rw [substitutionShape] at below member
  exact noEarlier below member

#print axioms checkedSegment
#print axioms contextAtSingleton
#print axioms actualNoDescent
end LTF.RULES.OriginSingleton
