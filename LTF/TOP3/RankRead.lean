import LTF.TOP3.RankBuild

/-! Inversion of a rank certificate at each actual constructor. -/
namespace LTF.TOP3.Command.Age.Rank
open LTF.A.Model LTF.LA2.Checker
open Height (Nonleaf)
variable {M : Type} [Ops M] [IsPA M] {K a b c d e g h i j k m n p q r t u v w x y z : M}

theorem readFlip (p : Graph (opposite a) x y) : Graph a y x := by
  obtain ⟨t,d,q⟩ := p
  rcases d _ _ _ q with ⟨b,e,r⟩|⟨_,_,_,_,_,_,e,_⟩|⟨_,_,_,e,_⟩|⟨n,_⟩
  · have eq : a = b := (pair_inj (pair_inj e).2).1
    rw [eq]
    exact ⟨t,d,r⟩
  · exact ((show (2 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact ((show (2 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj e).1)).elim
  exact (n (.inl ⟨a,rfl⟩)).elim

theorem readImp (p : Graph (arrow a b) x y) :
    ∃ i j u v, Graph a i j ∧ Graph b u v ∧ Higher j u x ∧ Higher i v y := by
  obtain ⟨t,d,q⟩ := p
  rcases d _ _ _ q with ⟨_,e,_⟩|⟨c,k,i,j,u,v,e,l,r,h⟩|⟨_,_,_,e,_⟩|⟨n,_⟩
  · exact ((show (3 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj e).1)).elim
  · have left : a = c := (pair_inj (pair_inj e).2).1
    have right : b = k := (pair_inj (pair_inj (pair_inj e).2).2).1
    rw [left,right]
    exact ⟨i,j,u,v,⟨t,d,l⟩,⟨t,d,r⟩,h⟩
  · exact ((show (3 : Nat) ≠ 4 by decide) (num_inj.mp (pair_inj e).1)).elim
  exact (n (.inr (.inl ⟨a,b,rfl⟩))).elim

theorem readAll (p : Graph (quant i a) x y) : ∃ k, Graph a k y ∧ x = S y := by
  obtain ⟨t,d,q⟩ := p
  rcases d _ _ _ q with ⟨_,e,_⟩|⟨_,_,_,_,_,_,e,_⟩|⟨_,c,k,e,r,h⟩|⟨n,_⟩
  · exact ((show (4 : Nat) ≠ 2 by decide) (num_inj.mp (pair_inj e).1)).elim
  · exact ((show (4 : Nat) ≠ 3 by decide) (num_inj.mp (pair_inj e).1)).elim
  · have eq : a = c := (pair_inj (pair_inj (pair_inj e).2).2).1
    rw [eq]
    exact ⟨k,⟨t,d,r⟩,h⟩
  exact (n (.inr (.inr ⟨i,a,rfl⟩))).elim

theorem readLeaf (p : Graph c x y) (h : ¬ Nonleaf c) : x = num 0 ∧ y = num 1 := by
  obtain ⟨t,d,q⟩ := p
  rcases d _ _ _ q with ⟨a,e,_⟩|⟨a,b,_,_,_,_,e,_⟩|⟨i,a,_,e,_⟩|v
  · exact (h (.inl ⟨a,e⟩)).elim
  · exact (h (.inr (.inl ⟨a,b,e⟩))).elim
  · exact (h (.inr (.inr ⟨i,a,e⟩))).elim
  exact v.2

#print axioms readImp
end LTF.TOP3.Command.Age.Rank
