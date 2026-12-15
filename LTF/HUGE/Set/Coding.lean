import LTF.HUGE.Set.Ground

/-! The language and tables exist internally at every internal width.
A single limit level bounds the finite trees. The assignment sets
and the full satisfaction relations need not lie at that level. -/
namespace LTF.HUGE.Standard
open G CHOICE
open B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop} {a b V f w : X}

theorem stageOf (h : RankStage r a V) : H6.Rank.Stage r a V := by
  obtain ⟨D,F,n,p,t,u,g⟩ := h
  refine ⟨D,F,n,⟨p,?_⟩,u,g⟩
  intro i m
  obtain ⟨j,l,k⟩ := t i m
  exact ⟨j,l,fun z d => (k z d).symm⟩

theorem ZFC.codingAt (Z : ZFC r) (lim : Limit r a) (stage : RankStage r a V)
    (omega : ∀ n, r n w ↔ InOmega r n) :
    Internal.Coding r (TOP2.internalForms r) w :=
  TOP2.internalCoding lim (stageOf stage) (fun n => (omega n).mp)
    (fun {_ _} => Z.extensionality) (Z.base w).rows (Z.ground w).power
    (fun p => Z.satisfies.zf (.sep p))

namespace ZFC
variable (Z : ZFC r)
include Z

theorem natOrd {x : X} (h : InOmega r x) : Ordinal r x := by
  let R := Z.base x
  obtain ⟨t,q⟩ := (Z.ground x).infinity
  refine Arithmetic.natInduct R q (Base.ordinalPure (r := r) .root) ?_ ?_ ((Z.natural x).mpr h)
  · intro z e
    exact ⟨fun x m => (e x m).elim,fun x m => (e x m).elim,fun x _ m => (e x m).elim⟩
  intro a _ oa b n
  rw [Z.successor_unique n (R.next a)]
  exact R.succOrd oa

theorem omegaLimit (omega : ∀ n, r n w ↔ InOmega r n) : Limit r w := by
  let R := Z.base w
  obtain ⟨t,q⟩ := (Z.ground w).infinity
  have num (i : X) : r i w ↔ Arithmetic.Natural r i :=
    (omega i).trans (Z.natural i).symm
  have ord (i : X) (m : r i w) := Z.natOrd ((omega i).mp m)
  refine ⟨⟨?_,fun i m => (ord i m).1,fun i j h k => R.compareOrd (ord i h) (ord j k)⟩,?_,?_⟩
  · intro i m j k
    exact (num j).mpr (Arithmetic.below R q ((num i).mp m) k)
  · intro no
    obtain ⟨z,e⟩ := (Z.ground w).empty
    exact no z ((num z).mpr (Arithmetic.zero R e))
  intro i m
  exact ⟨R.succ i,(num _).mpr (Arithmetic.succ R ((num i).mp m) (R.next i)),R.step i⟩

theorem coding (omega : ∀ n, r n w ↔ InOmega r n) :
    Internal.Coding r (TOP2.internalForms r) w :=
  Z.codingAt (Z.omegaLimit omega) ((Z.base w).stageAt (Z.omegaLimit omega).1) omega

#print axioms coding
end ZFC
end LTF.HUGE.Standard
