import LTF.RULES.Tag6Context

/-! A checked ordinary-tautology row may precede the original bad
replacement row.  At the latter row both strict segment priors follow
from the actual tape, including arbitrary internal cuts and drops. -/
namespace LTF.RULES.Tag6Padded
open Laver.Arith
open LTF.A.Model LTF.H6
open LTF.B.HeadCheck
open LTF.I.References (Segment Cut Checked satSegment)
variable {M : Type} [Ops M] [IsPA M]

def bottom : B.Fm := .neg (.all 0 (.eq 0 0))
def tautology : B.Fm := .imp bottom (.imp bottom bottom)
def tape : B.Tape :=
  B.single (.k bottom bottom) tautology ++ SubstFailure.tape

theorem checked (theory : B.Theory) : B.check theory tape tautology = true :=
  B.check_append (B.single_correct rfl)
    (B.check_iff.mp (SubstFailure.checked theory)).1

theorem verified :
    PA (B.prfAt (.num (B.tapeCode tape)) (.num tautology.code)) := by
  apply (B.prf_ground _ _).mpr
  rw [B.Prf_TE,B.Prf_code]
  exact checked _

private theorem twoDrops (first second index output : M)
    (drop : Drops (pair first (pair second (num 0))) index output) :
    output = pair first (pair second (num 0)) ∨
      output = pair second (num 0) ∨ output = num 0 := by
  let whole := pair first (pair second (num 0))
  let tail := pair second (num 0)
  have defined : Definable (fun i : M => ∀ u,
      Drops whole i u → u = whole ∨ u = tail ∨ u = num 0) := by
    unfold Definable
    apply dp_all
    apply dp_imp
    · exact app₂ (drops_def whole) (dt_var 1) (dt_var 0)
    · exact dp_or (dp_eq (dt_var 0) (dt_const whole))
        (dp_or (dp_eq (dt_var 0) (dt_const tail))
          (dp_eq (dt_var 0) (dt_const (num 0))))
  have all : ∀ u, Drops whole index u →
      u = whole ∨ u = tail ∨ u = num 0 := by
    apply induction_on index defined
    · intro u hu
      exact .inl (drops_zero.mp hu)
    · intro i ih u hu
      obtain ⟨x,_,_,_,_,previous⟩ := drops_pair.mp hu
      rcases ih _ previous with same | same | zero
      · exact .inr (.inl (pair_inj same).2)
      · exact .inr (.inr (pair_inj same).2)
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

/-- The newer row carries logical tag zero. No assumption on its
claimed output or on the old row is needed for the two priors. -/
theorem priors {ρ : Fin 6 → M} {head out args : M}
    (source : ρ 3 = row out (one 0 (pair (num 0) args)) (pair head (num 0))) :
    sat (ext (pair head (num 0)) ρ)
        (F.Internal.Code.below (I.References.segmentValid truth)) ∧
      sat (ext (pair head (num 0)) ρ)
        (F.Internal.Code.below (I.Lines.valid truth)) := by
  have segments : sat (ext (pair head (num 0)) ρ)
      (F.Internal.Code.below (I.References.segmentValid truth)) := by
    apply (I.Lines.below_iff ρ _ _).mpr
    intro t smaller
    apply (satSegment ρ t truth).mpr
    intro segment c check
    obtain ⟨index,host,drop,cut⟩ := segment
    rw [source] at drop
    rcases twoDrops _ head index host drop with same | same | zero
    · rw [same] at cut
      obtain ⟨entry,tail,shape⟩ := checkedPair check
      subst t
      obtain ⟨rest,eq,_⟩ := cut.peel
      have first := (pair_inj eq).1
      have shape : pair entry tail = row out (one 0 (pair (num 0) args)) tail := by
        rw [← first]
        rfl
      have proof := (I.Lines.prf (ext c (ext (pair entry tail) ρ))
        (.var 1) (.var 0)).mpr check
      have good := (Pieces.Logic.classify (ext c (ext (pair entry tail) ρ))
        (x := out) (p := tail) (b := args) (small (by decide : 0 < 7))
        shape proof).2
      apply (Pieces.read ρ c).mpr
      exact good.resolve_right (by
        rintro (u|u|u) <;> have := num_inj.mp u <;> omega)
    · rw [same] at cut
      have actual : Segment (pair head (num 0)) t :=
        ⟨num 0,pair head (num 0),drops_start _,cut⟩
      have same := Tag6Context.checkedSingleton actual check
      rw [same] at smaller
      exact (lt_irrefl _ smaller).elim
    · rw [zero] at cut
      have empty := cutZero cut
      obtain ⟨entry,tail,shape⟩ := checkedPair check
      exact (nonzero entry tail (shape.symm.trans empty)).elim
  have suffixes : sat (ext (pair head (num 0)) ρ)
      (F.Internal.Code.below (I.Lines.valid truth)) := by
    apply (I.Lines.below_iff ρ _ _).mpr
    intro t smaller
    exact Pieces.suffix ρ t
      ((I.Lines.below_iff ρ _ _).mp segments t smaller)
  exact ⟨segments,suffixes⟩

theorem context {ρ : Fin 6 → M} {head out args : M}
    (source : ρ 3 = row out (one 0 (pair (num 0) args)) (pair head (num 0)))
    (localCtx : SatCtx ρ (Time.localCtx r.plan)) :
    SatCtx (ext (pair head (num 0)) ρ) Pieces.ctx := by
  obtain ⟨segments,suffixes⟩ := priors source
  exact (((raise_iff (pair head (num 0))).mpr localCtx).cons suffixes).cons segments

private theorem kRowCode (a b c : B.Fm) (p : B.Tape) :
    (num (B.tapeCode (⟨c,.ax (.k a b)⟩ :: p)) : M) =
      row (num c.code)
        (one 0 (Diagonal.atom 0 (num a.code) (num b.code))) (num (B.tapeCode p)) := by
  simp only [B.tapeCode_cons,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons]
  <;> rfl

private theorem singleSubstCode (x y : Nat) (a c : B.Fm) :
    (num (B.tapeCode (B.single (.subst x y a) c)) : M) =
      row (num c.code) (one 0 (three 6 (num x) (num y) (num a.code))) (num 0) := by
  simp only [B.single,B.tapeCode,B.Line.code,B.Rule.code,B.Origin.code,
    B.node,B.encList,id_eq,numCons]
  <;> rfl

theorem failureShape :
    (num (B.tapeCode SubstFailure.tape) : M) =
      row (num SubstFailure.sentence.code)
        (one 0 (three 6 (num 6) (num 7) (num (SubstFailure.subject 6).code))) (num 0) :=
  singleSubstCode 6 7 (SubstFailure.subject 6) SubstFailure.sentence

theorem shape :
    (num (B.tapeCode tape) : M) =
      row (num tautology.code)
        (one 0 (Diagonal.atom 0 (num bottom.code) (num bottom.code)))
        (num (B.tapeCode SubstFailure.tape)) :=
  kRowCode bottom bottom tautology SubstFailure.tape

/-- A countercontext at a real checked suffix of the padded proof.
The remaining Time.localCtx hypothesis is not asserted satisfiable. -/
theorem countercontext {ρ : Fin 6 → M}
    (source : ρ 3 = num (B.tapeCode tape))
    (localCtx : SatCtx ρ (Time.localCtx r.plan)) :
    SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) Pieces.ctx ∧
      sat (ext (num (B.tapeCode SubstFailure.tape)) ρ) (Pieces.Logic.tag 6) ∧
      ¬ sat (ext (num (B.tapeCode SubstFailure.tape)) ρ)
        (I.References.segmentValid truth) := by
  have badShape : (num (B.tapeCode SubstFailure.tape) : M) =
      row (num SubstFailure.sentence.code)
        (one 0 (three 6 (num 6) (num 7) (num (SubstFailure.subject 6).code))) (num 0) :=
    singleSubstCode 6 7 (SubstFailure.subject 6) SubstFailure.sentence
  have ctx : SatCtx (ext (num (B.tapeCode SubstFailure.tape)) ρ) Pieces.ctx := by
    rw [badShape]
    apply context (out := num tautology.code)
      (args := pair (num bottom.code) (pair (num bottom.code) (num 0)))
      (localCtx := localCtx)
    have whole := source.trans shape
    rw [badShape] at whole
    exact whole
  refine ⟨ctx,?_,?_⟩
  · simp only [Pieces.Logic.tag,I.Instruction.starts,sat_ex,sat]
    exact ⟨pair (num 6) (pair (num 7) (pair (num (SubstFailure.subject 6).code) (num 0))),
      num SubstFailure.sentence.code,num 0,badShape⟩
  · intro valid
    have segment : Segment (ρ 3) (num (B.tapeCode SubstFailure.tape)) := by
      rw [source,shape]
      exact I.References.Segment.suffix (drops_next _ (drops_start _))
    have proof : Checked (num (B.tapeCode SubstFailure.tape))
        (num SubstFailure.sentence.code) :=
      (I.Lines.prf (M := M) Fin.elim0 (.num (B.tapeCode SubstFailure.tape))
        (.num SubstFailure.sentence.code)).mp (sound SubstFailure.oneLine Fin.elim0)
    exact SubstFailure.actual ((Pieces.read ρ _).mp
      ((satSegment ρ _ truth).mp valid segment _ proof))

theorem noTrial (origin : Pieces.Origin (Pieces.Logic.tag 6))
    {ρ : Fin 6 → M} (source : ρ 3 = num (B.tapeCode tape)) :
    ¬ SatCtx ρ (Time.localCtx r.plan) := by
  intro localCtx
  obtain ⟨ctx,tag,bad⟩ := countercontext source localCtx
  exact bad (soundCtx origin _ ctx tag)

#print axioms checked
#print axioms priors
#print axioms context
#print axioms countercontext
end LTF.RULES.Tag6Padded
