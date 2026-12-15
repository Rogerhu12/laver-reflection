import LTF.RULES.Tag6Boundary

/-! Recover both genuine segment-induction priors at a one-row tape.
The final countercontext is conditional on the unchanged Time.localCtx;
no existence of that trial or of its accepted translation is asserted. -/
namespace LTF.RULES.Tag6Context
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.I.References (Segment Cut Checked satSegment)
variable {M : Type} [Ops M] [IsPA M]

private theorem singleDrops (head index output : M)
    (drop : Drops (pair head (num 0)) index output) :
    output = pair head (num 0) ∨ output = num 0 := by
  let tape := pair head (num 0)
  have defined : Definable (fun i : M => ∀ u,
      Drops tape i u → u = tape ∨ u = num 0) := by
    unfold Definable
    apply dp_all
    apply dp_imp
    · exact app₂ (drops_def tape) (dt_var 1) (dt_var 0)
    · exact dp_or (dp_eq (dt_var 0) (dt_const tape))
        (dp_eq (dt_var 0) (dt_const (num 0)))
  have all : ∀ u, Drops tape index u → u = tape ∨ u = num 0 := by
    apply induction_on index defined
    · intro u hu
      exact .inl (drops_zero.mp hu)
    · intro i ih u hu
      obtain ⟨x,_,_,_,_,previous⟩ := drops_pair.mp hu
      rcases ih _ previous with same | zero
      · exact .inr (pair_inj same).2
      · exact (nonzero x u zero).elim
  exact all output drop

private theorem cutZero {c : M} (cut : Cut (num 0) c) : c = num 0 := by
  obtain ⟨width,tail,_,eq⟩ := cut
  apply le_antisymm ?_ (zero_le c)
  rw [eq]
  exact le_add_right c (mul width tail)

private theorem checkedPair {t c : M} (check : Checked t c) :
    ∃ head tail, t = pair head tail := by
  let ρ : Fin 2 → M := ext t (ext c Fin.elim0)
  have proof : sat ρ (B.prfAt (.var 0) (.var 1)) :=
    (I.Lines.prf ρ (.var 0) (.var 1)).mpr check
  have head := checkedHead ρ (.var 0) (.var 1) proof
  change Head t at head
  cases head <;> exact ⟨_,_,rfl⟩

/-- Any checked segment of a singleton is the complete singleton.
The result includes arbitrary internal cuts and drop counts. -/
theorem checkedSingleton {head t c : M}
    (segment : Segment (pair head (num 0)) t) (check : Checked t c) :
    t = pair head (num 0) := by
  obtain ⟨entry,tail,shape⟩ := checkedPair check
  subst t
  obtain ⟨index,host,drop,cut⟩ := segment
  rcases singleDrops head index host drop with same | zero
  · rw [same] at cut
    obtain ⟨rest,eq,subcut⟩ := cut.peel
    have fields := pair_inj eq
    have empty : rest = num 0 := fields.2.symm
    rw [empty] at subcut
    rw [cutZero subcut,fields.1]
  · rw [zero] at cut
    exact (nonzero entry tail (cutZero cut)).elim

/-- The two below hypotheses are constructed, not assumed. -/
theorem context {ρ : Fin 6 → M} {head : M}
    (source : ρ 3 = pair head (num 0))
    (localCtx : SatCtx ρ (Time.localCtx r.plan)) :
    SatCtx (ext (pair head (num 0)) ρ) Pieces.ctx := by
  have segments : sat (ext (pair head (num 0)) ρ)
      (F.Internal.Code.below (I.References.segmentValid truth)) := by
    apply (I.Lines.below_iff ρ _ _).mpr
    intro t smaller
    apply (satSegment ρ t truth).mpr
    intro segment c check
    rw [source] at segment
    have same := checkedSingleton segment check
    rw [same] at smaller
    exact (lt_irrefl _ smaller).elim
  have suffixes : sat (ext (pair head (num 0)) ρ)
      (F.Internal.Code.below (I.Lines.valid truth)) := by
    apply (I.Lines.below_iff ρ _ _).mpr
    intro t smaller
    exact Pieces.suffix ρ t
      ((I.Lines.below_iff ρ _ _).mp segments t smaller)
  exact (((raise_iff (pair head (num 0))).mpr localCtx).cons suffixes).cons segments

private theorem singleSubstCode (x y : Nat) (a c : B.Fm) :
    (num (B.tapeCode (B.single (.subst x y a) c)) : M) =
      row (num c.code) (one 0 (three 6 (num x) (num y) (num a.code))) (num 0) := by
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons]
  <;> rfl

/-- The actual old checked substitution leaf, with its entire original
Time and segment-induction context supplied by a single trial hypothesis. -/
theorem countercontext {ρ : Fin 6 → M}
    (source : ρ 3 = num (B.tapeCode SubstFailure.tape))
    (localCtx : SatCtx ρ (Time.localCtx r.plan)) :
    SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) Pieces.ctx ∧
      sat (ext (num (B.tapeCode SubstFailure.tape)) ρ) (Pieces.Logic.tag 6) ∧
      ¬ sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (I.References.segmentValid truth) := by
  have shape : (num (B.tapeCode SubstFailure.tape) : M) =
      row (num SubstFailure.sentence.code)
        (one 0 (three 6 (num 6) (num 7) (num (SubstFailure.subject 6).code))) (num 0) :=
    singleSubstCode 6 7 (SubstFailure.subject 6) SubstFailure.sentence
  have ctx : SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) Pieces.ctx := by
    rw [shape]
    exact context (source.trans shape) localCtx
  refine ⟨ctx,?_,?_⟩
  · simp only [Pieces.Logic.tag,I.Instruction.starts,sat_ex,sat]
    exact ⟨pair (num 6) (pair (num 7) (pair (num (SubstFailure.subject 6).code) (num 0))),
      num SubstFailure.sentence.code,num 0,shape⟩
  · intro valid
    have segment : Segment (ρ 3) (num (B.tapeCode SubstFailure.tape)) := by
      rw [source]
      exact I.References.Segment.suffix (drops_start _)
    have proof : Checked (num (B.tapeCode SubstFailure.tape))
        (num SubstFailure.sentence.code) :=
      (I.Lines.prf (M := M) Fin.elim0 (.num (B.tapeCode SubstFailure.tape))
        (.num SubstFailure.sentence.code)).mp (sound SubstFailure.oneLine Fin.elim0)
    exact SubstFailure.actual ((Pieces.read ρ _).mp
      ((satSegment ρ _ truth).mp valid segment _ proof))

/-- A necessary consequence of the literal original Origin.
This does not claim that the displayed accepted trial exists. -/
theorem noSingletonTrial (origin : Pieces.Origin (Pieces.Logic.tag 6))
    {ρ : Fin 6 → M} (source : ρ 3 = num (B.tapeCode SubstFailure.tape)) :
    ¬ SatCtx ρ (Time.localCtx r.plan) := by
  intro localCtx
  obtain ⟨ctx,tag,bad⟩ := countercontext source localCtx
  exact bad (soundCtx origin _ ctx tag)

#print axioms checkedSingleton
#print axioms context
#print axioms countercontext
#print axioms noSingletonTrial
end LTF.RULES.Tag6Context
