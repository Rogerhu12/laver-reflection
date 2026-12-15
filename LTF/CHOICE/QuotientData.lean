import LTF.CHOICE.TapeSeparation
import LTF.CHOICE.QuotientCode
import LTF.CHOICE.ZStage
import LTF.CHOICE.TapeSegment
import LTF.CHOICE.CommonOmega

namespace LTF.CHOICE
open A.Model DESCENT G Arithmetic
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {r : X → X → Prop}

theorem naturalIff (B : Base r) (inf : ∃ a, InductiveSet r a) (x : X) :
    Natural r x ↔ LTF.B.ArithGraph.InOmega r x := by
  refine Iff.trans ?_ (TOP3.Critical.natural x).symm
  constructor
  · intro h s z n
    obtain ⟨_,⟨a,_,e⟩,_⟩ := inf
    refine h s ⟨⟨a,z a e,e⟩,?_⟩
    intro y m
    obtain ⟨v,t⟩ := nextExists B y
    exact ⟨v,n y m v t,t⟩
  intro h s hs
  apply h s
  · intro y u
    obtain ⟨z,m,l⟩ := hs.1
    rw [B.ext y z (fun t => iff_of_false (u t) (l t))]
    exact m
  intro y m v t
  obtain ⟨p,mp,b⟩ := hs.2 y m
  rw [B.ext v p (fun z => (t z).trans (b z).symm)]
  exact mp

namespace Poset.Context
variable {P : Poset w.mem} {H : P.Cond → Prop}
  (C : P.Context H) (d : Definable (Lift.Trace w H)) (B : Base w.mem)
  (inf : ∃ a, InductiveSet w.mem a) (omega : C.Universe)
  (numbers : ∀ n, C.mem n omega ↔ Natural C.mem n)
  {l A : C.Universe} (lim : Limit C.mem l) (stage : RankStage C.mem l A)

include B inf in
theorem targetInfinity : ∃ a, InductiveSet C.mem a := by
  obtain ⟨a,t⟩ := inf
  exact ⟨C.check B a,sendInductive (C.initial B) t⟩

noncomputable def data : TapeModel.Data M C.Universe C.mem where
  toNaming := C.names d
  edge := C.quotientEdge d
  base := C.base B
  omega := omega
  natural n := (numbers n).trans (naturalIff (C.base B) (C.targetInfinity B inf) n)
  coding := TOP2.internalCoding lim (Scheme.stageIff.mpr stage)
    (fun n h => (naturalIff (C.base B) (C.targetInfinity B inf) n).mp ((numbers n).mp h))
    (fun {_ _} => (C.base B).ext _ _) (C.base B).rows (C.base B).power (C.base B).separationValid

end Poset.Context
#print axioms Poset.Context.data
end LTF.CHOICE
