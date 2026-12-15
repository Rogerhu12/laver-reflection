import LTF.RULES.KeyGraph
import LTF.RULES.CodeMap

/-! Exact shape inversion and invariance of value keys under changes
to protected names. No well-formedness restriction is used here. -/
namespace LTF.RULES.Key
open Laver.Arith
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Constructor negCode)
open Aliases (Adds)
open Norm (EqualScope)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}
  {u v e f t c d r i j k l : M}

private theorem splitAtom {a b : Nat} (h : atom a i j = atom b k l) : i = k ∧ j = l :=
  ⟨(pair_inj (pair_inj h).2).1,(pair_inj (pair_inj (pair_inj h).2).2).1⟩

theorem Graph.eq (f : Graph u e (atom 0 i j) d) :
    ∃ k l, d = atom 0 k l ∧ Index u e i k ∧ Index u e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.eq i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,m,n⟩

theorem Graph.mem (f : Graph u e (atom 1 i j) d) :
    ∃ k l, d = atom 1 k l ∧ Index u e i k ∧ Index u e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.mem i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,m,n⟩

theorem Graph.neg (f : Graph u e (negCode i) d) :
    ∃ k, d = negCode k ∧ Graph u e i k := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.neg i)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain rfl : i = a := (pair_inj (pair_inj q).2).1
  exact ⟨k,r,t,v,cert⟩

theorem Graph.imp (f : Graph u e (atom 3 i j) d) :
    ∃ k l, d = atom 3 k l ∧ Graph u e i k ∧ Graph u e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.imp i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,⟨t,v,cert⟩,⟨t,w,cert⟩⟩

theorem Graph.all (f : Graph u e (atom 4 i j) d) :
    ∃ k l, d = atom 4 (boundKey i) l ∧ Adds u i k ∧ Graph k e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.all i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,v,t,w,cert⟩

theorem Graph.other (h : ¬ Constructor c) (f : Graph u e c d) : c = d := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨_,g⟩|⟨a,b,k,l,⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact g
  · exact (h (.eq _ _)).elim
  · exact (h (.mem _ _)).elim
  · exact (h (.neg _)).elim
  · exact (h (.imp _ _)).elim
  · exact (h (.all _ _)).elim

theorem uniform (scope : EqualScope u v) (same : Outside u e f)
    (a : Graph u e c d) (b : Graph v f c r) : d = r := by
  let P := fun c => ∀ u v d r, EqualScope u v → Outside u e f →
    Graph u e c d → Graph v f c r → d = r
  have dp : Definable P := by
    unfold Definable P
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · unfold EqualScope
      apply dp_all
      apply dp_iff <;> apply dp_bit <;> apply dt_var
    apply dp_imp
    · unfold Outside
      apply dp_all
      apply dp_imp
      · apply dp_not
        apply dp_bit <;> apply dt_var
      apply dp_all
      apply dp_iff <;> apply Assignment.dpLookup <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_imp
    · apply app₄ defGraph <;> first | apply dt_var | apply dt_const
    apply dp_eq <;> apply dt_var
  suffices P c from this u v d r scope same a b
  apply strong_induction_on c dp
  intro c ih u v d r scope same a b
  by_cases kind : Constructor c
  · cases kind with
    | eq i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.eq
      obtain ⟨_,_,rfl,x',y'⟩ := b.eq
      rw [Index.unique (x.move scope same) x',Index.unique (y.move scope same) y']
    | mem i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.mem
      obtain ⟨_,_,rfl,x',y'⟩ := b.mem
      rw [Index.unique (x.move scope same) x',Index.unique (y.move scope same) y']
    | neg i =>
      obtain ⟨_,rfl,x⟩ := a.neg
      obtain ⟨_,rfl,y⟩ := b.neg
      rw [ih i (Choice.negSmall i) u v _ _ scope same x y]
    | imp i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.imp
      obtain ⟨_,_,rfl,x',y'⟩ := b.imp
      rw [ih i (Choice.leftSmall 3 i j) u v _ _ scope same x x',
        ih j (Choice.rightSmall 3 i j) u v _ _ scope same y y']
    | all i j =>
      obtain ⟨u',_,rfl,au,x⟩ := a.all
      obtain ⟨v',_,rfl,av,y⟩ := b.all
      rw [ih j (Choice.rightSmall 4 i j) u' v' _ _ (scope.more au av)
        (same.more au) x y]
  · exact (a.other kind).symm.trans (b.other kind)

theorem unique (a : Graph u e c d) (b : Graph u e c r) : d = r :=
  uniform (fun _ => Iff.rfl) (fun _ _ _ => Iff.rfl) a b

theorem Graph.changeScope (scope : EqualScope u v) (a : Graph u e c d) : Graph v e c d := by
  obtain ⟨r,b⟩ := total e c v
  have eq := uniform scope (fun _ _ _ => Iff.rfl) a b
  rwa [← eq] at b

theorem Graph.protectedChange {z : M} (hidden : bit u i)
    (step : Assignment.Change e i z f) (a : Graph u e c d) : Graph u f c d := by
  obtain ⟨r,b⟩ := total f c u
  have eq := uniform (fun _ => Iff.rfl) (Outside.changed hidden step) a b
  rwa [← eq] at b

theorem defined (u e : M) : Definable₂ (Graph u e) := by
  unfold Definable₂
  apply app₄ defGraph
  · apply dt_const
  · apply dt_const
  · apply dt_var
  · apply dt_var

def morphism (u e : M) : CodeMap.Morphism (Graph u e) where
  total c := total e c u
  unique a b := unique a b
  negative a := a.neg
  implication a := a.imp

theorem leaf (a : Graph u e c d) (h : Free.Leaf c) : Free.Leaf d := by
  obtain ⟨i,j,eq | eq | eq⟩ := h
  · subst c
    obtain ⟨k,l,rfl,_,_⟩ := a.eq
    exact ⟨k,l,.inl rfl⟩
  · subst c
    obtain ⟨k,l,rfl,_,_⟩ := a.mem
    exact ⟨k,l,.inr (.inl rfl)⟩
  · subst c
    obtain ⟨_,l,rfl,_,_⟩ := a.all
    exact ⟨boundKey i,l,.inr (.inr rfl)⟩

#print axioms uniform
#print axioms Graph.protectedChange
#print axioms morphism
end LTF.RULES.Key
