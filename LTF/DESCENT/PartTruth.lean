import LTF.DESCENT.RepairOps
import LTF.DESCENT.Clip

/-! Satisfaction below the cut is defined by lifting the clipped
assignment. On every formula this is exactly upper satisfaction. -/
namespace LTF.DESCENT.World
open LTF.A.Model LTF.H6 LTF.B.HeadCheck LTF.RULES.RawTree
open LTF.LA2.Checker (WF)
open LTF.DESCENT.Code
variable {M Y : Type} [Ops M] [IsPA M] (U : World M Y) (b : Y)

def partTruth (p e : M) := ∃ f, Related U U (U.clip b) e f ∧ U.holds (Repair.code p) f

theorem truthAt {p e f : M} (r : Related U U (U.clip b) e f) :
    U.partTruth b p e ↔ U.holds (Repair.code p) f := by
  constructor
  · rintro ⟨g,s,h⟩
    exact (U.agree (Repair.formed p) g f (fun k _ => (s k).trans (r k).symm)).mp h
  exact fun h => ⟨f,r,h⟩

variable {U b}
theorem underPut {e f : M} (r : Related U U (U.clip b) e f) (i : M) (x : U.Part b) :
    Related U U (U.clip b) (U.put e i x.val) (U.put f i x.val) := by
  have h := r.put i x.val
  rwa [U.oldClip b x.property] at h

variable (U b) (base : U.mem (U.read (num 1)) b)
include base

theorem truthDef : Definable₂ (U.partTruth b) := by
  have eq (p f : M) : U.holds (Repair.code p) f ↔
      ∃ q, Repair.code p = q ∧ U.holds q f :=
    ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,e,h⟩ => e.symm ▸ h⟩
  simp only [Definable₂,partTruth,eq]
  apply dp_ex
  apply dp_and
  · apply (U.clipMap b base).relatedDef <;> apply dt_var
  apply dp_ex
  apply dp_and
  · apply app₂ Repair.defined <;> apply dt_var
  apply app₂ U.defined <;> apply dt_var

theorem partAll (w : Witnesses U (Subtype.val : U.Part b → Y)) (i p e : M) :
    U.partTruth b (each i p) e ↔ ∀ x : U.Part b, U.partTruth b p (U.put e i x.val) := by
  obtain ⟨f,r⟩ := (U.clipMap b base).transport e
  rw [U.truthAt b r,Repair.allOp,U.allAt]
  constructor
  · exact fun h x => (U.truthAt b (underPut r i x)).mpr (h x.val)
  intro h y
  apply Classical.byContradiction
  intro bad
  have old : Old U (Subtype.val : U.Part b → Y) f :=
    fun k => ⟨⟨_,U.inPart b base (U.value e k)⟩,(r k).symm⟩
  obtain ⟨x,hx⟩ := w _ f i (wfNegIntro (Repair.formed p)) old ⟨y,(U.negAt _ _).mpr bad⟩
  exact (U.negAt _ _).mp hx ((U.truthAt b (underPut r i x)).mp (h x))

end LTF.DESCENT.World
