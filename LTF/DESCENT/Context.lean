import LTF.DESCENT.Schemes

/-!
Track the exact context in PieceZF, with the original origin at slot 0,
conclusion at slot 1, segment at slot 2 and six live trial coordinates.
The test alone is insufficient. Both implications below keep all of the
hypotheses. In particular only the two fixed cases are equivalent to
excluding the entire tested context.
-/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.B (ZAx)
open LTF.B.HeadCheck
open LTF.B.Raw.ZACode (fixed scheme sepA replA sep_iff repl_iff)
open LTF.H6.Pieces.ZF (Case frame)
open LTF.L1.ZFStep (test src)
open LTF.F.Internal (skip)
variable {M : Type} [Ops M] [IsPA M]

def scope (b : B.Raw.A) : Context 9 := test b :: src :: raiseCtx frame
def Excluded (b : B.Raw.A) := Proof (scope b) (.neg (.eq (.num 0) (.num 0)))

theorem resultAt (ρ : Fin 9 → M) :
    sat ρ (skip truth).lift ↔ Pieces.Good (ρ 1) := by
  rw [Form.lift,sat_sub,skip,sat_sub,truth,Free.bottom,Free.holdsAt]
  rfl

theorem fixedCode {z : ZAx} {ρ : Fin 9 → M} (h : sat ρ (test (fixed z))) :
    ρ 0 = num z.code ∧ ρ 1 = num z.form.code := by
  rw [L1.ZFStep.test,satGraph,valPair] at h
  obtain ⟨w,u,d⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons z.code z.form.code)) h
  have eq := (runId u).symm.trans (runLit d)
  rw [numCons] at eq
  exact pair_inj eq

theorem ofExcluded {b : B.Raw.A} (e : Excluded b) : Case b := by
  unfold Case
  apply I.consequence
  intro N _ _ ρ hs
  exact (soundCtx e ρ hs rfl).elim

theorem fixedBoundary {z : ZAx} (bad : ∀ (N : Type) [Ops N] [IsPA N], Refuted N z) :
    Case (fixed z) ↔ Excluded (fixed z) := by
  refine ⟨fun c => ?_,ofExcluded⟩
  unfold Excluded
  apply I.consequence
  intro N _ _ ρ hs _
  have g := (resultAt ρ).mp (soundCtx c ρ hs)
  rw [(fixedCode (z := z) (ρ := ρ) (hs _ (.head _))).2] at g
  exact bad N g

theorem unionBoundary : Case (fixed .union) ↔ Excluded (fixed .union) :=
  fixedBoundary noUnion

theorem powerBoundary : Case (fixed .power) ↔ Excluded (fixed .power) :=
  fixedBoundary noPower

def excludesInstance (z : ZAx) : Form 9 :=
  .neg (.and (.eq (.var 0) (.num z.code)) (.eq (.var 1) (.num z.form.code)))

/-- Produce the *internal* test from a concrete external certificate by
the actual compiled graph. No inversion on nonstandard codes is used. -/
theorem instanceRun {b : B.Raw.A} {z : ZAx}
    (pass : b.run (B.cons z.code z.form.code) = 1)
    (ρ : Fin 9 → M) (ho : ρ 0 = num z.code) (hc : ρ 1 = num z.form.code) :
    sat ρ (test b) := by
  have d := sound (b.ground pass) (M := M) Fin.elim0
  rw [satGraph] at d
  change Runs b (num (B.cons z.code z.form.code)) (num 1) at d
  rw [numCons] at d
  rw [L1.ZFStep.test,satGraph,valPair]
  change Runs b (pair (ρ 0) (ρ 1)) (num 1)
  rw [ho,hc]
  exact d

theorem required {b : B.Raw.A} {z : ZAx}
    (pass : b.run (B.cons z.code z.form.code) = 1)
    (bad : ∀ (N : Type) [Ops N] [IsPA N], Refuted N z) (c : Case b) :
    Proof (src :: raiseCtx frame) (excludesInstance z) := by
  apply I.consequence
  intro N _ _ ρ hs ph
  have eq := (sat_and ..).mp ph
  have g := (resultAt ρ).mp (soundCtx c ρ (hs.cons (instanceRun pass ρ eq.1 eq.2)))
  have ec : ρ 1 = num z.form.code := eq.2
  rw [ec] at g
  exact bad N g

theorem sepNeeded (c : Case (scheme 7 sepA)) :
    Proof (src :: raiseCtx frame) (excludesInstance (.sep inhabitedMatrix)) :=
  required ((sep_iff _ _).mpr ⟨inhabitedMatrix,rfl,rfl⟩) noSeparation c

theorem replNeeded (c : Case (scheme 8 replA)) :
    Proof (src :: raiseCtx frame) (excludesInstance (.repl nextMatrix)) :=
  required ((repl_iff _ _).mpr ⟨nextMatrix,rfl,rfl⟩) noReplacement c

end LTF.DESCENT
