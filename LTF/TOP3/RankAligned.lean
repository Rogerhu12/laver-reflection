import LTF.TOP3.RankCost
import LTF.TOP3.SyntaxShape

/-! A rank certificate can be copied along a common recorded shape.
The two formula codes need not have the same variables or size.
Only the first code is used to bound the recursion. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.I.References
open LTF.TOP3.Command.Syntax (Aligned Records tower)
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {m a b d t z : M} {R : M → M → Prop}

private def CopyAt (R : M → M → Prop) (m : M) :=
  ∀ a b h i j, tower (S m) = h → lt a h → Aligned R m a b → Graph a i j → Graph b i j

private theorem copyDef (f : Definable₂ R) : Definable (CopyAt R) := by
  have k := Syntax.alignedDef f
  have g := Syntax.towerDef (M := M)
  unfold Definable CopyAt S
  repeat' first
    | apply dpGraph
    | apply app₂ (R := fun i j => tower i = j) g
    | apply app₄ (R := fun n a u (_ : M) => Aligned R n a u) (l := fun _ => num 0) k
    | apply dp_all
    | apply dp_imp
    | apply dp_lt
    | apply dt_add
    | apply dt_var
    | apply dt_const

private theorem copyRank (f : Definable₂ R) (m : M) : CopyAt R m := by
  apply induction_on m (copyDef f)
  · intro a b h i j k size rel g
    rw [← k,Syntax.rise,Syntax.start,pow_zero,numeral 0] at size
    have bound := lt_succ.mp size
    have small : ¬ Nonleaf a := by
      rintro (⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;>
        exact not_lt_of_le bound (pair_pos ..)
    obtain ⟨rfl,rfl⟩ := readLeaf g small
    exact leaf (rel.leaf small)
  intro n prior a b h i j k size rel g
  rw [← k] at size
  by_cases node : Nonleaf a
  · rcases node with ⟨x,rfl⟩|⟨x,y,rfl⟩|⟨u,x,rfl⟩
    · obtain ⟨y,rfl⟩ := rel.flipShape.mp ⟨x,rfl⟩
      exact flip (prior _ _ _ _ _ rfl (Syntax.smallerNeg size) rel.underFlip (readFlip g))
    · obtain ⟨u,v,rfl⟩ := rel.arrowShape.mp ⟨x,y,rfl⟩
      obtain ⟨i₁,j₁,i₂,j₂,l,r,p,q⟩ := readImp g
      obtain ⟨e,h⟩ := rel.underImp
      obtain ⟨left,right⟩ := Syntax.smallerArrow size
      exact implies (prior _ _ _ _ _ rfl left e l) (prior _ _ _ _ _ rfl right h r) p q
    obtain ⟨v,y,rfl⟩ := rel.quantShape.mp ⟨u,x,rfl⟩
    obtain ⟨i₀,q,rfl⟩ := readAll g
    exact binder v (prior _ _ _ _ _ rfl (Syntax.smallerAll size) rel.underBinder.2 q)
  obtain ⟨rfl,rfl⟩ := readLeaf g node
  exact leaf (rel.leaf node)

theorem alignedRank (f : Definable₂ R) (size : lt a (tower (S m))) (align : Aligned R m a b) :
    yes a = yes b ∧ no a = no b :=
  unique (copyRank f m a b _ _ _ rfl size align (value a)) (value b)

theorem sameRank (size : lt a (tower (S m))) (ca : Records m a z) (cb : Records m b z) :
    yes a = yes b ∧ no a = no b :=
  alignedRank (Syntax.matchingDef m a b) size (Syntax.aligned ca cb)

theorem checkedRank (hit : Segment d t) (ok : Checked t a)
    (ca : Records (add (Syntax.peak d) (Syntax.peak d)) a z)
    (cb : Records (add (Syntax.peak d) (Syntax.peak d)) b z) :
    yes a = yes b ∧ no a = no b :=
  sameRank (Syntax.segmentCode (Syntax.peakBound d) hit ok).1 ca cb

#print axioms alignedRank
#print axioms checkedRank
end LTF.TOP3.Command.Age.Rank
