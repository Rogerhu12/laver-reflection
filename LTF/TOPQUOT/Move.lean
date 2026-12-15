import LTF.DESCENT.Part
import LTF.TOPQUOT.Reindex
import LTF.TOPQUOT.Extensional

/-! Transfer internal Tarski–Vaught tests across a projection.
In the original structure the parameters must be chosen inside
the old row, even when their input names denote other representatives. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]

namespace Presentation
variable {w : World M X} {T : Language} (D : Presentation w T Y)

theorem move {a : X} {b : Y} (s : Segment w a) (row : D.RowImage a b)
    (down : G.Closed D.mem b) : Segment D.world b := by
  refine ⟨(row _).mpr ⟨_,s.base,rfl⟩,down,?_⟩
  intro p e i wf old hit
  obtain ⟨f,k,r⟩ := D.oldEnv row s.base old
  have adjust (x : X) :
      w.atSlot (T.code p) f i x ↔ D.world.atSlot p e i (D.proj x) :=
    (D.slot wf f i x).symm.trans (D.reading.congr p (r.put i (D.proj x)))
  obtain ⟨y,yes⟩ := hit
  obtain ⟨x,rfl⟩ := D.rep y
  obtain ⟨z,hz,wit⟩ := s.tv _ f i (T.formed wf) k ⟨x,(adjust x).mpr yes⟩
  exact ⟨D.proj z,(row _).mpr ⟨z,hz,rfl⟩,(adjust z).mp wit⟩

end Presentation

section
open LTF.TOP2.Branch.Merge
variable {w : World M X} (L : Base w.mem)

theorem extSegment {a : X} (s : Segment w a) :
    Segment (extWorld w L) (L.cls a) :=
  (merged w L).move s (fun _ => L.mem_cls) (L.closed s.closed)

end

namespace Segment
variable {w : World M X} {a : X} (s : Segment w a)
include s

theorem witnesses : Witnesses w (Subtype.val : w.Part a → X) := by
  intro p e i wf old yes
  have low : Below w a e := by
    intro k
    obtain ⟨x,hx⟩ := old k
    rw [← hx]
    exact x.property
  obtain ⟨x,hx,hit⟩ := s.tv _ _ _ wf low yes
  exact ⟨⟨x,hx⟩,hit⟩

end Segment
#print axioms extSegment
#print axioms Segment.witnesses
end LTF.TOPQUOT
