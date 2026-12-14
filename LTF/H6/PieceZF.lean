import LTF.H6.Segments
import LTF.H6.Foundation
import LTF.H6.FreeExt
import LTF.H6.FreeInfinity
import LTF.H6.FreeRegression
import LTF.LZ.Horn

/-! Check the exact conclusion of an arbitrary ZF segment. The direct
scan, Horn catalogue and splice are distinguished before inspecting
the axiom code. The four solved literals are proved in the new context. -/
namespace LTF.H6.Pieces.ZF
open Laver.Arith LTF.A.Model
open LTF.I.References (inTape)
open LTF.B.Raw.ZACode
open LTF.B.HeadCheck
open LTF.B.Internal LTF.B.Internal.Replay
open LTF.F.Internal (skip)
open LTF.L1.ZFStep (checked src noSplice)
open LTF.B (ZAx)

def frame : Context 8 :=
  B.prfAt (.var 1) (.var 0) ::
    raiseCtx (inTape :: I.Instruction.zf (.var 0) :: ctx)

theorem trace : Proof frame checked := by
  apply I.consequence
  intro M _ _ ρ g
  have h : sat ρ (I.Instruction.zf (.var 0)).lift := g _ (.tail _ (.tail _ (.head _)))
  rw [Form.lift,sat_sub] at h
  simp only [I.Instruction.zf,I.Instruction.starts,sat_ex,sat] at h
  obtain ⟨z,a,p,e⟩ := h
  change ρ 1 = row a (one 0 (one 7 z)) p at e
  have pr : sat ρ (B.prfAt (.var 1) (.var 0)) := g _ (.head _)
  have pass : a = ρ 0 ∧ Runs B.Raw.zf (pair z (ρ 0)) (num 1) := by
    rw [B.prfAt,satUnion,satUnion] at pr
    rcases pr with direct|horn|mix
    · rw [satGraph,valPair] at direct
      exact LZ.directChecked e direct
    · exact LZ.Catalogue.fixedSource ρ (.var 1) (.var 0) horn a p z e
    · exact (noSplice ρ a (one 7 z) p e mix).elim
  rw [pass.1] at e
  rw [checked,sat_ex]
  refine ⟨z,(sat_and ..).mpr ⟨?_,?_⟩⟩
  · rw [src,sat_ex]
    exact ⟨p,e⟩
  · rw [L1.ZFStep.test,satGraph,valPair]
    exact pass.2

def Case (b : B.Raw.A) := Proof (L1.ZFStep.test b :: src :: raiseCtx frame) (skip truth).lift

theorem joinCases {a b : B.Raw.A} (l : Case a) (r : Case b) : Case (eitherA a b) := by
  unfold Case
  apply I.consequence
  intro N _ _ ρ h
  have rest : SatCtx ρ (src :: raiseCtx frame) := fun _ hi => h _ (.tail _ hi)
  have e : sat ρ (L1.ZFStep.test (eitherA a b)) := h _ (.head _)
  rw [L1.ZFStep.test,satGraph] at e
  rcases runEither (a := a) (b := b) e with ha|hb
  · exact soundCtx l ρ (rest.cons ((satGraph ..).mpr ha))
  · exact soundCtx r ρ (rest.cons ((satGraph ..).mpr hb))

theorem fixedCase (z : ZAx) (v : Proof []
    (Free.validF Tower.selector (.num 0 : Term 0) (.num z.form.code))) : Case (fixed z) := by
  unfold Case
  apply I.consequence
  intro N _ _ ρ g
  have h : sat ρ (L1.ZFStep.test (fixed z)) := g _ (.head _)
  rw [L1.ZFStep.test,satGraph,valPair] at h
  obtain ⟨w,u,d⟩ := runEq (a := B.Raw.A.id) (b := .lit (B.cons z.code z.form.code)) h
  have eq := (runId u).symm.trans (runLit d)
  rw [numCons] at eq
  have code : ρ 1 = num z.form.code := (pair_inj eq).2
  rw [Form.lift,sat_sub,skip,sat_sub,truth,Free.bottom,Free.holdsAt]
  change Good (ρ 1)
  rw [code]
  exact (Free.sat_valid (M := N) Fin.elim0 _ _ _).mp (sound v Fin.elim0)

theorem extensional : Case (fixed .ext) := fixedCase .ext Free.extensionalPA
theorem empty : Case (fixed .empty) := fixedCase .empty (Free.emptyPA _)
theorem pairing : Case (fixed .pair) := fixedCase .pair (Free.pairPA _)
theorem infinity : Case (fixed .infinity) := fixedCase .infinity (Free.infinityPA _)

theorem foundation : Case (fixed .foundation) := fixedCase .foundation Free.foundationPA

theorem line
    (unions : Case (fixed .union)) (powers : Case (fixed .power))
    (sep : Case (scheme 7 sepA)) (repl : Case (scheme 8 replA)) :
    Origin (I.Instruction.zf (.var 0)) := by
  have casesAt : Case B.Raw.zf :=
    joinCases extensional (joinCases empty (joinCases pairing (joinCases unions
      (joinCases powers (joinCases infinity (joinCases foundation (joinCases sep repl)))))))
  unfold Origin I.References.segmentValid I.References.unguarded
  apply Proof.intro
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  apply Proof.exE trace
  have both := Proof.here (.and src (L1.ZFStep.test B.Raw.zf)) (raiseCtx frame)
  exact (((Proof.intro (Proof.intro casesAt)).more _).mp both.fst).mp both.snd

#print axioms trace
#print axioms extensional
#print axioms infinity
#print axioms foundation
#print axioms line
end LTF.H6.Pieces.ZF
