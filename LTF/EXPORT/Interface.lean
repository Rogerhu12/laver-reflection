import LTF.A.PeriodReduction
import LTF.B.Recode.Scheme

/-! The fixed writer keeps the original arithmetic instance u. A construction
of its independent translation and proof tape is converted to the literal
two-slot PA statement before being passed to A4. -/
namespace LTF.EXPORT
open Laver.Arith (PA Term Form)
open LTF.A.Model
open LTF.A.Outer (fixed single instanceGraph)
open LTF.I.Direct (independent)

variable {M : Type} [Ops M]

/-- Select (v,u,e,[k],fixed), exactly as Period.writerRow. -/
def outputEnv (k u e v : M) : Fin 5 → M :=
  ext v (ext u (ext e (ext (pair k (num 0))
    (ext (val Fin.elim0 (fixed : Term 0)) Fin.elim0))))

/-- Internal construction obligation. This is not a completed writer. -/
def OutputConstruction : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M] (k u : M),
    sat (ext u (ext k Fin.elim0))
      (instanceGraph fixed (single (.var 1)) (.var 0)) →
    ∃ v, B.Recode.Built v ∧ ∀ e, sat (outputEnv k u e v) independent.translate

private theorem writerSlots (p : Form 5) (k u e v : M) :
    sat (ext v (ext e (ext u (ext k Fin.elim0)))) (p.sub A.Period.writerRow) ↔
      sat (outputEnv k u e v) p := by
  rw [sat_sub]
  have h : (fun i => val (ext v (ext e (ext u (ext k Fin.elim0))))
      (A.Period.writerRow i)) = outputEnv k u e v := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => rfl
    | ⟨j+5,h⟩ => omega
  rw [h]

/-- A constructed proof is checked at the same instance; no standardness
assumption is made about the exponent, instance, translation or tape. -/
theorem ofOutputs (out : OutputConstruction) : A.Period.Uniform := by
  change PA (.all (.all A.Period.writer))
  apply completeness
  intro M _ _
  change ∀ k u : M, sat (ext u (ext k Fin.elim0)) A.Period.writer
  intro k u
  change sat (ext u (ext k Fin.elim0))
      (instanceGraph fixed (single (.var 1)) (.var 0)) →
    sat (ext u (ext k Fin.elim0)) (.ex (.ex (.and
      (independent.translate.sub A.Period.writerRow)
      (independent.proof.sub A.Period.writerRow))))
  intro hi
  obtain ⟨v,built,tr⟩ := out M k u hi
  obtain ⟨e,pf⟩ := built.out u (pair k (num 0))
    (val Fin.elim0 (fixed : Term 0))
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨v,?_⟩
  rw [sat_and]
  exact ⟨(writerSlots _ k u e v).mpr (tr e), (writerSlots _ k u e v).mpr pf⟩

theorem tapeOfOutputs (out : OutputConstruction) (c : B.UpperInput) :
    A.Period.Tape c :=
  A.Period.tapeOfUniform c (ofOutputs out)

theorem upperOfOutputs (out : OutputConstruction) (c : B.UpperInput) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  A.Period.upper c (tapeOfOutputs out c)

#check ofOutputs
#check tapeOfOutputs
#check upperOfOutputs
#print axioms ofOutputs
#print axioms tapeOfOutputs
#print axioms upperOfOutputs
end LTF.EXPORT
