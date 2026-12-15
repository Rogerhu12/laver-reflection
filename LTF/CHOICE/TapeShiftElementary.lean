import LTF.CHOICE.TapeShiftTruth
import LTF.CHOICE.TapeRank

namespace LTF.CHOICE.Base
open G Poset
variable {X : Type} {r : X → X → Prop} (B : Base r)
variable {a b c i j x y z u v t V W f g : X}

open TOP2.RangeCut (Inside Point)
variable {A C ω l k e : X} {h : Point r A → Point r C}
include B

theorem shiftElementary
    (left : Limit r l) (src : RankStage r l A) (right : Limit r k) (tgt : RankStage r k C)
    (lift : Elementary (Inside r A) (Inside r C) h)
    (v : r V A) (image : (h ⟨V,v⟩).val = W)
    (small : TOP2.RankBound r V) (large : TOP2.RankBound r W)
    (numbers : ∀ n, r n ω ↔ LTF.B.ArithGraph.InOmega r n)
    (fix : ∀ n : Point r A, r n.val ω → (h n).val = n.val)
    (map : MapsTo r e V W) (act : ∀ x : Point r A, r x.val V → Reads r e x.val (h x).val) :
    G.Internal.Elementary r (TOP2.internalForms r) ω e V W := by
  subst W
  have d : Shift.Bridge r A C l k ω e h ⟨V,v⟩ :=
    ⟨B,left,src,right,tgt,small,large,lift,numbers,fix,map,act⟩
  exact d.internal

theorem shiftBelow
    (left : Limit r l) (src : RankStage r l A) (right : Limit r k) (tgt : RankStage r k C)
    (lift : Elementary (Inside r A) (Inside r C) h)
    (v : r V A) (image : (h ⟨V,v⟩).val = W)
    (numbers : ∀ n, r n ω ↔ LTF.B.ArithGraph.InOmega r n)
    (fix : ∀ n : Point r A, r n.val ω → (h n).val = n.val)
    (map : MapsTo r e V W) (act : ∀ x : Point r A, r x.val V → Reads r e x.val (h x).val)
    (α : Limit r a) (β : Limit r b) (source : RankStage r a V) (target : RankStage r b W)
    (low : r ω a) (ab : r a b) (bc : r b c)
    (nat : ∀ n, r n ω ↔ Arithmetic.Natural r n)
    (m : r x ω) (crit : Scheme.Critical r e a x) :
    Scheme.Below r c x :=
  ⟨(nat _).mp m,ω,a,b,nat,α,β,low,ab,bc,V,W,e,
    source,target,B.shiftElementary left src right tgt lift v image
      (TOP2.rankBound α (Scheme.stageIff.mpr source))
      (TOP2.rankBound β (Scheme.stageIff.mpr target)) numbers fix map act,crit⟩

#print axioms shiftElementary
#print axioms shiftBelow
end LTF.CHOICE.Base
