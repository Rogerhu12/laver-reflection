import LTF.HUGE.Collapse.Agreement
import LTF.HUGE.Collapse.Family

/-! Geometry and syntax are imposed on one and the same coordinate.
The language at every internal width lies in the stage at omega,
which is small below the first cardinal. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n w K D o L M V W : X}

def Ready (r : X → X → Prop) (M W w : X) :=
  ∀ i, r i w → ∃ F T, Witnesses r M W i F T

theorem Ready.elementary (h : Ready r M W w) (E : Inverse r e V M W)
    (coding : Internal.Coding r (TOP2.internalForms r) w) :
    Internal.Elementary r (TOP2.internalForms r) w e V W := by
  refine ⟨E.maps,?_⟩
  intro i m
  obtain ⟨F,T,p⟩ := h i m
  obtain ⟨S,q⟩ := coding.truth i V F m p.lang
  exact ⟨F,S,T,p.lang,q,p.target,p.agreement E q⟩

namespace Family
variable (F : Family r I U n w K k t D o)
include F

theorem finiteStage (C : Catalogue r t L) :
    Large r U (fun x => ∀ z, r z (C.Z.B.stage w) → Hull r L x z) := by
  have wk := (F.A.info F.A.first).2.1
  have small := (F.S.good F.drops).stages C.Z F.S.kord w wk
  have e := small.enumerate C.Z F.S.kord ⟨w,wk⟩
  exact includeSmall F.S C e (C.Z.B.stageMono C.lim.1 (F.S.top.1 k F.A.kt w wk))

theorem coordinates (Z : ZFC r) (C : Catalogue r t L) :
    Large r U (fun x => ∃ M, Geometry r t x M ∧ Ready r M (C.Z.B.stage t) w) := by
  have p := (geometry F.S C).both (finiteClosures F.S C) F.S.F
  have q := (F.finiteStage C).both
    (testAll F.S C (F.A.info F.A.first).2.1 (Z.coding F.A.omega)) F.S.F
  apply (p.both q F.S.F).mono
  rintro x ⟨⟨⟨M,b,H⟩,pairs,adj⟩,low,tests⟩
  have R := TOP2.rankBound (Z.omegaLimit F.A.omega) (stageOf (C.Z.B.stageAt F.A.ordW))
  have u : Sub r (C.Z.B.stage w) M := fun z h => (b z).mpr (low z h)
  have fc : FiniteClosure r M w := by
    refine ⟨fun i l => u i (R.natural ((F.A.omega i).mp l)),?_,?_⟩
    · exact fun i hi j hj z o => (b z).mpr (pairs i ((b i).mp hi) j ((b j).mp hj) z o)
    exact fun i hi j hj z o => (b z).mpr (adj i ((b i).mp hi) j ((b j).mp hj) z o)
  refine ⟨M,H,?_⟩
  intro i l
  obtain ⟨A,T,lang,truth,test⟩ := tests i l
  refine ⟨A,T,fun j h => fc.nums j (F.A.ordW.1 i l j h),?_,
    fc.tuples C.Z F.A.ind F.A.nat l,lang,truth,test.set b⟩
  exact fun z h => u z (lang.2 _ (R.generated ((F.A.omega i).mp l)) z h)

end Family
#print axioms Family.coordinates
#print axioms Ready.elementary
end LTF.HUGE.Standard.Collapse
