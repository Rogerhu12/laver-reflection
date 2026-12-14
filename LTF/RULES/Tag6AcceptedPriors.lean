import LTF.RULES.Tag6Trial

/-! Acceptance, a true arithmetic payload, and both real below priors
do not supply an original Free reading for a replacement axiom.
The trial/value requirements of the full H6 context are deliberately
absent here; Tag6Trial proves they cannot be supplied in this example. -/
namespace LTF.RULES.Tag6AcceptedPriors
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.I.References (Segment Checked satSegment)
variable {M : Type} [Ops M] [IsPA M]

def ctx : Context 7 :=
  [F.Internal.Code.below (I.References.segmentValid truth),
   F.Internal.Code.below (I.Lines.valid truth),
   I.datum.accepted.lift.lift.lift.lift,
   A.Outer.payload (.var 6) (.var 5) (.num 0)]

private theorem arithmetic {ρ : Fin 7 → M}
    (form : ρ 6 = num Tag6Accepted.source.code) (arguments : ρ 5 = num 0) :
    sat ρ (A.Outer.payload (.var 6) (.var 5) (.num 0)) := by
  rw [A.Outer.payload,I.Lines.ternary]
  change sat (ext (ρ 6) (ext (ρ 5) (ext (num 0) Fin.elim0)))
    (A.payloadG (.var 0) (.var 1) (.var 2)).out
  rw [form,arguments]
  have actual := sound Tag6Trial.payloadZero (M := M) Fin.elim0
  rw [A.Outer.payload,I.Lines.ternary] at actual
  exact actual

/-- A countermodel to the proposed local transfer from arithmetic truth,
the original acceptance predicate and the real induction priors. -/
theorem countermodel {ρ : Fin 6 → M}
    (form : ρ 5 = num Tag6Accepted.source.code) (arguments : ρ 4 = num 0)
    (source : ρ 3 = num (B.tapeCode Tag6Padded.tape)) :
    SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) ctx ∧
      sat (ext (num (B.tapeCode SubstFailure.tape)) ρ) (Pieces.Logic.tag 6) ∧
      ¬ sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (I.References.segmentValid truth) := by
  have priors : sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (F.Internal.Code.below (I.References.segmentValid truth)) ∧
      sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (F.Internal.Code.below (I.Lines.valid truth)) := by
    rw [Tag6Padded.failureShape]
    apply Tag6Padded.priors
    have whole := source.trans Tag6Padded.shape
    rw [Tag6Padded.failureShape] at whole
    exact whole
  have accepted : sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
      I.datum.accepted.lift.lift.lift.lift :=
    (sat_lift ..).mpr (Tag6Accepted.acceptedAt ρ form arguments source)
  have empty : SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) [] := by
    simp [SatCtx]
  refine ⟨(((empty.cons (arithmetic (ρ := ext (num (B.tapeCode SubstFailure.tape)) ρ) form arguments)).cons accepted).cons priors.2).cons
    priors.1,?_,?_⟩
  · simp only [Pieces.Logic.tag,I.Instruction.starts,sat_ex,sat]
    exact ⟨pair (num 6) (pair (num 7) (pair (num (SubstFailure.subject 6).code) (num 0))),
      num SubstFailure.sentence.code,num 0,Tag6Padded.failureShape⟩
  · intro valid
    have segment : Segment (ρ 3) (num (B.tapeCode SubstFailure.tape)) := by
      rw [source,Tag6Padded.shape]
      exact I.References.Segment.suffix (drops_next _ (drops_start _))
    have checked : Checked (num (B.tapeCode SubstFailure.tape))
        (num SubstFailure.sentence.code) :=
      (I.Lines.prf (M := M) Fin.elim0 (.num (B.tapeCode SubstFailure.tape))
        (.num SubstFailure.sentence.code)).mp (sound SubstFailure.oneLine Fin.elim0)
    exact SubstFailure.actual ((Pieces.read ρ _).mp
      ((satSegment ρ _ truth).mp valid segment _ checked))

theorem existsCountermodel :
    ∃ σ : Fin 7 → M, SatCtx σ ctx ∧ sat σ (Pieces.Logic.tag 6) ∧
      ¬ sat σ (I.References.segmentValid truth) := by
  let ρ : Fin 6 → M := ext (num 0) (ext (num 0) (ext (num 0)
    (ext (num (B.tapeCode Tag6Padded.tape))
      (ext (num 0) (ext (num Tag6Accepted.source.code) Fin.elim0)))))
  exact ⟨ext (num (B.tapeCode SubstFailure.tape)) ρ,
    countermodel (ρ := ρ) rfl rfl rfl⟩

#print axioms countermodel
#print axioms existsCountermodel
end LTF.RULES.Tag6AcceptedPriors
