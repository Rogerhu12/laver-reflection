import LTF.TOP3.MatrixTwinDef
import LTF.TOP3.MatrixTwinAtoms
import LTF.TOP3.MatrixTwinOps
import LTF.TOP3.RankAligned
import LTF.TOP3.CommandLocal

/-! Induction over the original internal path limit. Both signs are
preserved on each active part of the row. No well-formedness test
is inserted into the checker. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

open Env (Coupled PartialBijection)
open Syntax (Aligned tower)
variable {raw : M → M → M → Prop} {p : Env.Finite P b} {C : Chain T h H l X}

private def InBand (C : Chain T h H l X) (p : Env.Finite P b) (d K R B v : M)
    (F : M → M → Prop) (m : M) :=
  ∀ a u z, tower (S m) = z → lt a z → lt a d → lt u d → Aligned F m a u →
    Corresponds C.series (Env.slots p d) K R B v (Coupled d b F) a u

private theorem bandDef (C : Chain T h H l X) (p : Env.Finite P b) (d K R B v : M)
    (r : Definable₂ F) : Definable (InBand C p d K R B v F) := by
  have q := correspondsDef C (Env.liftFinite p d) K R B v (Env.coupledDef d b r)
  have e := Syntax.alignedDef r
  unfold Definable InBand S
  repeat' first
    | apply app₂ (R := fun i j : M => tower i = j) Syntax.towerDef
    | apply app₂ q
    | apply app₄ (R := fun n a u (_ : M) => Aligned F n a u) (l := fun _ => num 0) e
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

theorem wideOf (hi : le (add R (S (S (Syntax.peak d)))) H) (f : lt a d) : Wide R H a :=
  ⟨le_trans (add_le_add_left (smaller f).1 R) hi,le_trans (add_le_add_left (smaller f).2 R) hi⟩

theorem corresponding
    (g : Lines C.series (Env.edit p d) (atomAt C.series raw U d b) K R B v d)
    (hi : le (add R (S (S (Syntax.peak d)))) H) (r : Definable₂ F) (inj : PartialBijection F)
    (size : lt a (tower (S m))) (f : lt a d) (k : lt u d) (e : Aligned F m a u) :
    Corresponds C.series (Env.slots p d) K R B v (Coupled d b F) a u := by
  have move := Env.coupledMove p d F
  suffices InBand C p d K R B v F m from this a u _ rfl size f k e
  apply induction_on m (bandDef C p d K R B v r)
  · intro a u z h low f k e
    rw [← h,Syntax.rise,Syntax.start,pow_zero,numeral 0] at low
    have zero : le a (num 0) := lt_succ.mp low
    have small : ¬ Height.Nonleaf a := by
      rintro (⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;>
        exact not_lt_of_le zero (pair_pos ..)
    exact pairLeaf g f k (wideOf hi f) move small (e.leaf small) (pairedAtoms p e f k)
  intro n ih a u z h low f k e
  rw [← h] at low
  by_cases node : Height.Nonleaf a
  · rcases node with ⟨x,rfl⟩|⟨x,y,rfl⟩|⟨i,x,rfl⟩
    · obtain ⟨b,rfl⟩ := e.flipShape.mp ⟨x,rfl⟩
      exact pairFlip g f k
        (ih _ _ _ rfl (Syntax.smallerNeg low) (lt_trans (Height.negSmall _) f)
          (lt_trans (Height.negSmall _) k) e.underFlip)
    · obtain ⟨i,j,rfl⟩ := e.arrowShape.mp ⟨x,y,rfl⟩
      obtain ⟨s,t⟩ := Syntax.smallerArrow low
      obtain ⟨q,w⟩ := e.underImp
      exact pairArrow g f k (wideOf hi f) (Rank.alignedRank r low e)
        (ih _ _ _ rfl s (lt_trans (Height.left ..) f) (lt_trans (Height.left ..) k) q)
        (ih _ _ _ rfl t (lt_trans (Height.right ..) f) (lt_trans (Height.right ..) k) w)
    obtain ⟨j,y,rfl⟩ := e.quantShape.mp ⟨i,x,rfl⟩
    have t := ih _ _ _ rfl (Syntax.smallerAll low) (lt_trans (Height.sub ..) f)
      (lt_trans (Height.sub ..) k) e.underBinder.2
    refine pairBind g f k (wideOf hi f) move t.1.2 ?_
    intro x live
    exact Env.projectBoth inj (varLow f) (varLow k) e.underBinder.1 (t.2.2 x live)
  exact pairLeaf g f k (wideOf hi f) move node (e.leaf node) (pairedAtoms p e f k)

#print axioms corresponding
end LTF.TOP3.Command.Age.Matrix
