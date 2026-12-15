import LTF.CHOICE.Arithmetic
import LTF.HUGE.Seed.Finish
import LTF.Transfer.Remaining

/-! The forward consequences need only the seed construction and
elimination of choice. In particular growth does not require any
analysis of an ultrapower. -/
namespace LTF.Transfer
open LTF.A.Model hiding slot
open LaverReflection (slot prfTE)
open Laver.Arith (PA Form)
open HUGE (prfHuge)
variable {M : Type} [Ops M] [IsPA M]

theorem remove : HUGE.ChoiceRemoval := CHOICE.arithmetic
theorem seedReplacement : HUGE.EmbeddingsToMeasures :=
  fun A _ _ => HUGE.Rows.replaceHuge
    (HUGE.instantiateSeed (HUGE.Finite.seed.mp HUGE.Standard.derivedTape) A)

theorem toEmbeddings (a q : M) (g : Graph a q) (p : Proves prfHuge a q) : Proves prfTE a q := by
  have d : Proves prfPlus a q :=
    HUGE.Rows.sameSentence HUGE.Rows.decodes_H HUGE.Rows.decodes_E (seedReplacement M) a q p
  exact ((equiv_iff prfPlus prfTE).mp (sound remove Fin.elim0) a q g).mp d

def inclusion : Form 0 :=
  (LaverReflection.each fun a => LaverReflection.each fun q =>
    LaverReflection.arr (arGraph a q) (LaverReflection.arr (prov prfHuge q) (prov prfTE q))) 0

theorem forward : PA inclusion := by
  apply completeness
  intro A _ _
  simp only [inclusion,LaverReflection.each,LaverReflection.arr,
    prov,LaverReflection.someF,sat,sat_ex]
  intro a q g d
  exact toEmbeddings a q g d

theorem hugeReflection : PA (.imp LaverReflection.LT HUGE.RFNHuge) := by
  apply completeness
  intro A _ _
  rw [sat,HUGE.RFNHuge,reflected_iff translatedAligned HUGE.schemeAligned]
  intro lt b a hit
  have d := ((sat_iff ..).mp (sound (M := A) TOPQUOT.proof Fin.elim0)).mp lt
  have q := (reflected_iff translatedAligned HUGE.pureAligned).mp d
  obtain ⟨u,t,i,h,v⟩ := hit
  exact q b a ⟨u,t,i,h,toEmbeddings _ _ (compressed h) v⟩

theorem transportBound (B : LaverReflection.T → LaverReflection.F)
    (h : PA (GROWTH.consequence B prfTE)) : PA (GROWTH.consequence B prfHuge) := by
  apply completeness
  intro A _ _
  rw [GROWTH.consequence_iff]
  exact fun lt a q g p => (GROWTH.consequence_iff B prfTE).mp
    (sound h Fin.elim0) lt a q g (toEmbeddings a q g p)

theorem measureGrowth (h : Growth) : WitnessBound :=
  transportBound GROWTH.witnesses (pureGrowth h)

#check (hugeReflection : PA (.imp LaverReflection.LT HUGE.RFNHuge))
#print axioms remove
#print axioms forward
#print axioms hugeReflection
#print axioms measureGrowth
end LTF.Transfer
