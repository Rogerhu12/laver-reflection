import LTF.RULES.KeyUnique
import LTF.RULES.RawFormation

/-! Reverse constructor equations for actual-value keys. Because
unrecognized input nodes are retained unchanged, their images cannot
have a recognized constructor. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Constructor negCode)
open Aliases (Adds)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {u e c d i j k l : M}

private theorem splitAtom {a b : Nat} (h : atom a i j = atom b k l) : i = k ∧ j = l :=
  ⟨(pair_inj (pair_inj h).2).1,(pair_inj (pair_inj (pair_inj h).2).2).1⟩

theorem Graph.outputEq (g : Graph u e c (atom 0 i j)) :
    ∃ a b, c = atom 0 a b ∧ Index u e a i ∧ Index u e b j := by
  obtain ⟨t,root,cert⟩ := g
  rcases cert _ _ _ root with ⟨no,q⟩ |
    ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · rw [q] at no
    exact (no (.eq i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom r
  exact ⟨a,b,q,m,n⟩

theorem Graph.outputMem (g : Graph u e c (atom 1 i j)) :
    ∃ a b, c = atom 1 a b ∧ Index u e a i ∧ Index u e b j := by
  obtain ⟨t,root,cert⟩ := g
  rcases cert _ _ _ root with ⟨no,q⟩ |
    ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · rw [q] at no
    exact (no (.mem i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom r
  exact ⟨a,b,q,m,n⟩

theorem Graph.outputNeg (g : Graph u e c (negCode i)) :
    ∃ a, c = negCode a ∧ Graph u e a i := by
  obtain ⟨t,root,cert⟩ := g
  rcases cert _ _ _ root with ⟨no,q⟩ |
    ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · rw [q] at no
    exact (no (.neg i)).elim
  all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
  obtain rfl : i = k := (pair_inj (pair_inj r).2).1
  exact ⟨a,q,t,v,cert⟩

theorem Graph.outputImp (g : Graph u e c (atom 3 i j)) :
    ∃ a b, c = atom 3 a b ∧ Graph u e a i ∧ Graph u e b j := by
  obtain ⟨t,root,cert⟩ := g
  rcases cert _ _ _ root with ⟨no,q⟩ |
    ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · rw [q] at no
    exact (no (.imp i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom r
  exact ⟨a,b,q,⟨t,v,cert⟩,⟨t,w,cert⟩⟩

theorem Graph.outputAll (g : Graph u e c (atom 4 (boundKey i) j)) :
    ∃ a v, c = atom 4 i a ∧ Adds u i v ∧ Graph v e a j := by
  obtain ⟨t,root,cert⟩ := g
  rcases cert _ _ _ root with ⟨no,q⟩ |
    ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · rw [q] at no
    exact (no (.all (boundKey i) j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
  have parts := splitAtom r
  obtain rfl : i = a := bound_inj parts.1
  obtain rfl : j = l := parts.2
  exact ⟨b,k,q,v,t,w,cert⟩

theorem leafReflect (g : Graph u e c d) (leaf : Free.Leaf d) : Free.Leaf c := by
  obtain ⟨i,j,kind⟩ := leaf
  rcases kind with rfl | rfl | rfl
  · obtain ⟨a,b,eq,_,_⟩ := g.outputEq
    exact ⟨a,b,.inl eq⟩
  · obtain ⟨a,b,eq,_,_⟩ := g.outputMem
    exact ⟨a,b,.inr (.inl eq)⟩
  · obtain ⟨t,root,cert⟩ := g
    rcases cert _ _ _ root with ⟨no,q⟩ |
      ⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
    · rw [q] at no
      exact (no (.all i j)).elim
    all_goals try (have clash := num_inj.mp (pair_inj r).1; omega)
    exact ⟨a,b,.inr (.inr q)⟩

#print axioms Graph.outputAll
#print axioms leafReflect
end LTF.RULES.Key
