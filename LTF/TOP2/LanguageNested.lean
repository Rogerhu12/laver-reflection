import LTF.TOP2.LanguageBlocks
import LTF.TOP2.LanguageUpper

/-!
# Three actual limit witnesses on a single graded program

The extra positive root is scheduled alongside the original rows,
the table matrices and the diagonal test. The same branch still signs
the common-history goal. There is no claim of positivity for the
history itself.
-/
namespace LTF.TOP2.Branch.FullInput.Nested
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B (Fm ZAx)
open LTF.B.ArithGraph (Scoped existsF conj mem holds_ex holds_conj holds_mem)
open LTF.B.EmbeddingFormula (limit)
open LTF.TOP3.Command.Heredity.Expiry
open Bill (queries flatten program)
variable {M α : Type} [Ops M] [IsPA M]

def roots (more : List Fm) := extras ++ ([Blocks.formula] ++ more)

def stream (ss rs ps more : List Fm) : Form 9 :=
  readF (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots more))

private theorem singletonClosed : ∀ a ∈ [Blocks.formula], ∀ i, a.free i = false := by
  intro a ha
  have e : a = Blocks.formula := List.mem_singleton.mp ha
  rw [e]
  exact Blocks.closed

theorem cofinal (ss rs ps : List Fm) (ρ : Fin 8 → M)
    (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (check (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots [])) ρ) :=
  Added.cofinal (queries (flatten :: (tableMatrices ++ (diagonal.body :: ss)))) rs
    (tests ps) [Blocks.formula] singletonClosed Blocks.paid ρ bad

theorem extended (ss rs ps more : List Fm) {cost : Nat}
    (closed : ∀ a ∈ more, ∀ i, a.free i = false) (paid : Added.Paid more cost)
    (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    Late (check (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots more)) ρ) := by
  refine Added.cofinal (queries (flatten :: (tableMatrices ++ (diagonal.body :: ss)))) rs
    (tests ps) ([Blocks.formula] ++ more) ?_ (Added.combine Blocks.paid paid) ρ bad
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact singletonClosed a h
  exact closed a h

theorem onBranch (ss rs ps more : List Fm) (ρ : Fin 8 → M)
    (late : Late (check (program (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots more)) ρ)) :
    ∃ t : Traced (signal (stream ss rs ps more) ρ) Equalities,
      Blocks.Nested (Equalities.mem t) ∧
      RangeCut.Five (Equalities.mem t) ∧ RangeCut.Previous (Equalities.mem t) ∧
      G.Rows (Equalities.mem t) ∧ (∃ z, ∀ x, ¬ Equalities.mem t x z) ∧
      (∀ z ∈ axiomsAt (diagonal.body :: ss) rs, B.Valid (Equalities.mem t) z.form) ∧
      (∀ a ∈ more, Traced (signal (stream ss rs ps more) ρ) (Positive Bill.origin a)) ∧
      Traced (signal (stream ss rs ps more) ρ)
        (Bill.Evidence (axiomsAt (diagonal.body :: ss) rs) (tests ps)) := by
  obtain ⟨t,cuts,prev,rows,empty,_,law,cert⟩ :=
    stageCutsOfLate (tableMatrices ++ (diagonal.body :: ss)) rs (tests ps) ρ
      (fs := roots more) (.head _) (.tail _ (.head _)) late
  obtain ⟨_,extra⟩ := Bill.collect (axiomsAt (diagonal.body :: ss) rs) (tests ps) (roots more) ρ late
  have valid := Bill.closedValid Blocks.closed t (extra Blocks.formula (.tail _ (.tail _ (.head _))))
  exact ⟨t,Blocks.nested valid (Equalities.obj t (num 0)),cuts,prev,rows,empty,law,
    fun a ha => extra a (.tail _ (.tail _ (.tail _ ha))),cert⟩

theorem atBad (ss rs ps : List Fm) (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ t : Traced (signal (stream ss rs ps []) ρ) Equalities,
      Blocks.Nested (Equalities.mem t) ∧ G.Rows (Equalities.mem t) ∧
      TableSeparation (Equalities.mem t) := by
  obtain ⟨t,h,_,_,rows,_,law,_⟩ := onBranch ss rs ps [] ρ (cofinal ss rs ps ρ bad)
  exact ⟨t,h,rows,fun q hq => law _ (scheduled (diagonal.body :: ss) rs hq)⟩

def sentence : Scoped 0 :=
  existsF (existsF (existsF (conj (limit 0) (conj (limit 1)
    (conj (limit 2) (conj (mem 0 1) (mem 1 2)))))))

theorem holdsSentence {r : α → α → Prop} {θ : Nat → α} :
    B.Fm.Holds r θ sentence.body ↔ Blocks.Nested r := by
  simp only [sentence,holds_ex,holds_conj,holds_limit,holds_mem,Blocks.Nested]
  <;> rfl

theorem sequent (ss rs ps : List Fm) (c : Term 8) :
    Proof retained (Top.part (levels (stream ss rs ps []) c) 0 sentence) := by
  apply I.consequence
  intro N _ _ ρ ctx
  have bad := TrialLower.badAt ρ (fun _ h => ctx _ (.tail _ h)) (ctx _ (.head _))
  obtain ⟨t,h,_⟩ := atBad ss rs ps ρ bad
  let R := reading (stream ss rs ps []) c ρ (Equalities.atoms t)
  have read := R.part sentence ρ
    (fun i => Equalities.obj t (ρ (TOP3.Reading.index 0 i))) rfl (fun _ => rfl)
  exact (read.trans holdsSentence).mpr h

#print axioms cofinal
#print axioms extended
#print axioms onBranch
#print axioms atBad
#print axioms sequent
end LTF.TOP2.Branch.FullInput.Nested
