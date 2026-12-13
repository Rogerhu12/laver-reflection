import LTF.C.Hierarchy
import LTF.C.Local
import LTF.C.Closure
namespace LTF.C.World
open Ctx
variable {U : Type} (W : World U)

theorem smallPure (W : World U) : W.Pure4 W.Small := by
  intro I c d b G A vd vb vG vA
  have HD : c.D (fun i => W.Lim (d i) ∧ W.Lim (b i) ∧
      ∃ X, W.InV (c.height i) X ∧ (W.IsOrd (d i) ∧ X = W.V (d i)) ∧
      ∃ Y, W.InV (c.height i) Y ∧ (W.IsOrd (b i) ∧ Y = W.V (b i)) ∧
        W.Test (c.height i) X Y (G i) ∧ W.GraphCuts (c.height i) (d i) Y (G i) ∧
        W.Reports X Y (G i) (A i)) := by
    repeat' first | apply limit | apply layer | apply test | apply graphCuts | apply reports | defstep
  apply HD.congr
  intro i hi
  have l := c.lim i hi
  constructor
  · rintro ⟨ld,lb,_,_,⟨_,rfl⟩,_,_,⟨_,rfl⟩,tc,cut,rep⟩
    obtain ⟨f,m,e⟩ := (W.test_iff l ld lb (W.ord_of_inV ld.1 l.1 (vd.ok hi))
      (W.ord_of_inV lb.1 l.1 (vb.ok hi))).mp tc
    exact ⟨f, ⟨ld,lb,e⟩, m, (graphCuts_iff ld.1 (vd.ok hi) l.1 m e).mp cut, (reports_iff m e).mp rep⟩
  · rintro ⟨f,e,m,cut,rep⟩
    have dl := W.ord_of_inV e.lo.1 l.1 (vd.ok hi)
    have bl := W.ord_of_inV e.hi.1 l.1 (vb.ok hi)
    exact ⟨e.lo,e.hi,_,W.v_inV dl,⟨e.lo.1,rfl⟩,_,W.v_inV bl,⟨e.hi.1,rfl⟩,
      (W.test_iff l e.lo e.hi dl bl).mpr ⟨f,m,e.el⟩,
      (graphCuts_iff e.lo.1 (vd.ok hi) l.1 m e.el).mpr cut, (reports_iff m e.el).mpr rep⟩

theorem hasPure (W : World U) : W.Pure4 (fun l d A _ _ => W.HasSmall l d A) := by
  intro I c d A _ _ vd vA _ _
  unfold HasSmall
  repeat' first | apply W.smallPure | defstep

end LTF.C.World
