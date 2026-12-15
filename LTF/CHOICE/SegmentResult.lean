import LTF.CHOICE.Truncate
import LTF.CHOICE.TapeSegmentZF
import LTF.CHOICE.TapeDownEmbeds
import LTF.CHOICE.TapeShiftElementary

/-! Arithmetic readback from a single co-selected rank segment. None of
the ambient naturals are required to be in the image of the PA numerals. -/
namespace LTF.CHOICE
open G A.Model DESCENT
variable {M X Y : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {r : Y → Y → Prop} {l A : Y} {d : M}

theorem segmentResult (D : TapeModel.Data M Y r) (B : Base w.mem)
    (inf : ∃ a, InductiveSet w.mem a) {f : X → Y} (J : Initial w.mem r f)
    (eq : Definable₂ (fun i j => f (w.read i) = D.read j))
    (lim : Limit r l) (stage : RankStage r l A) (big : r D.omega l)
    (reg : ∀ x, r x A → Collapse.RegularOn r x l)
    (well : ∀ x, ∃ W, Collapse.WellOrdered (TOP3.Separator.Inside r A) x W)
    (upper : Scheme.Below r l (f (k.number d))) : Realized w d := by
  let u : {z // r z A} := ⟨D.omega,D.ordinalBelow lim.1 stage big⟩
  let v := D.world A u
  have b : Base v.mem := D.baseSegment A u lim stage reg big
  have i : ∃ a, InductiveSet v.mem a := D.infSegment A u lim stage big
  have bound := D.bound lim stage
  have ax := D.axioms A u lim stage reg bound.closed
    (fun _ h _ t => bound.containSubset h t) b i well
  apply D.result A u J eq bound.closed B inf b i ax d
  intro m small
  apply D.downEmbeds A u lim stage reg big
  let C := D.compare A u J eq bound.closed B inf b i
  have e : f (k.number m) = ((numerals b i).number m).val := C.numberEq k (numerals b i) m
  rw [← e]
  apply upper.restrict D.base D.inductiveOmega
  rcases small with h|rfl
  · exact .inl ((J.edge _ _).mp (((w.numberCopy k (TOP3.Critical.adjoin B.rows)).order m d).mpr h))
  exact .inr rfl

namespace Poset.Context
variable {P : Poset w.mem} {H : P.Cond → Prop} (C : P.Context H)
  (tr : Definable (Lift.Trace w H)) (B : Base w.mem) (inf : ∃ a, InductiveSet w.mem a)

include tr inf in
theorem realize {l A : C.Universe} (lim : Limit C.mem l) (stage : RankStage C.mem l A)
    (big : ∃ o, (∀ x, C.mem x o ↔ Arithmetic.Natural C.mem x) ∧ C.mem o l)
    (reg : ∀ x, C.mem x A → Collapse.RegularOn C.mem x l)
    (well : ∀ x, ∃ W, Collapse.WellOrdered (TOP3.Separator.Inside C.mem A) x W)
    (upper : Scheme.Below C.mem l (C.check B (k.number d))) : Realized w d := by
  obtain ⟨o,h,t⟩ := big
  let D := C.data tr B inf o h lim stage
  exact segmentResult D B inf (C.initial B) (C.quotientCheck tr B) lim stage t reg well upper

#print axioms realize
end Poset.Context
end LTF.CHOICE
