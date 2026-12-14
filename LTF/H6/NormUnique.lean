import LTF.H6.Normalize

/-! Uniqueness of the normalization graph, including agreement when
different certificates for the protected names have the same bits. -/
namespace LTF.H6.Norm
open Laver.Arith
open LTF.A.Model
open Diagonal (atom)
open Choice (Constructor negCode)
open Aliases (First Adds Allowed)
variable {M : Type} [Ops M] {n : Nat}
  {u v e t c d r i j k l : M}

def EqualScope (u v : M) := ∀ i, bit u i ↔ bit v i

theorem EqualScope.more (h : EqualScope u v) (a : Adds u i k) (b : Adds v i l) :
    EqualScope k l :=
  fun j => (a j).trans ((or_congr (h j) Iff.rfl).trans (b j).symm)

theorem EqualScope.move (h : EqualScope u v) (f : First v e i j) :
    First u e i j := by
  have eq : Allowed u e i = Allowed v e i := by
    funext k
    apply propext
    unfold Allowed
    rw [h i,h k]
  unfold First
  rw [eq]
  exact f

variable [IsPA M]

private theorem splitAtom {a b : Nat} (h : atom a i j = atom b k l) : i = k ∧ j = l :=
  ⟨(pair_inj (pair_inj h).2).1,(pair_inj (pair_inj (pair_inj h).2).2).1⟩

theorem Graph.eq (f : Graph u e (atom 0 i j) d) :
    ∃ k l, d = atom 0 k l ∧ First u e i k ∧ First u e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.eq i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,m,n⟩

theorem Graph.mem (f : Graph u e (atom 1 i j) d) :
    ∃ k l, d = atom 1 k l ∧ First u e i k ∧ First u e j l := by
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
    ∃ k l, d = atom 4 i l ∧ Adds u i k ∧ Graph k e j l := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨no,_⟩|⟨a,b,k,l,⟨m,n,⟨q,r⟩|⟨q,r⟩⟩|⟨q,r,v⟩|⟨q,r,v,w⟩|⟨q,r,v,w⟩⟩
  · exact (no (.all i j)).elim
  all_goals try (have clash := num_inj.mp (pair_inj q).1; omega)
  obtain ⟨rfl,rfl⟩ := splitAtom q
  exact ⟨k,l,r,v,t,w,cert⟩

private theorem Graph.other (h : ¬ Constructor c) (f : Graph u e c d) : c = d := by
  obtain ⟨t,root,cert⟩ := f
  rcases cert _ _ _ root with ⟨_,g⟩|⟨a,b,k,l,⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact g
  · exact (h (.eq _ _)).elim
  · exact (h (.mem _ _)).elim
  · exact (h (.neg _)).elim
  · exact (h (.imp _ _)).elim
  · exact (h (.all _ _)).elim

theorem uniform (h : EqualScope u v) (f : Graph u e c d) (g : Graph v e c r) : d = r := by
  let P := fun z => ∀ u v d r, EqualScope u v → Graph u e z d → Graph v e z r → d = r
  have dp : Definable P := by
    unfold Definable P EqualScope
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · apply dp_all
      apply dp_iff <;> apply dp_bit <;> definable
    apply dp_imp
    · apply app₄ defGraph <;> definable
    apply dp_imp
    · apply app₄ defGraph <;> definable
    apply dp_eq <;> definable
  suffices P c from this _ _ _ _ h f g
  apply strong_induction_on c dp
  intro z ih u v d r eq a b
  by_cases k : Constructor z
  · cases k with
    | eq i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.eq
      obtain ⟨_,_,rfl,x',y'⟩ := b.eq
      rw [Aliases.unique x (eq.move x'),Aliases.unique y (eq.move y')]
    | mem i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.mem
      obtain ⟨_,_,rfl,x',y'⟩ := b.mem
      rw [Aliases.unique x (eq.move x'),Aliases.unique y (eq.move y')]
    | neg i =>
      obtain ⟨_,rfl,x⟩ := a.neg
      obtain ⟨_,rfl,y⟩ := b.neg
      rw [ih i (Choice.negSmall _) _ _ _ _ eq x y]
    | imp i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.imp
      obtain ⟨_,_,rfl,x',y'⟩ := b.imp
      rw [ih i (Choice.leftSmall _ _ _) _ _ _ _ eq x x',
        ih j (Choice.rightSmall _ _ _) _ _ _ _ eq y y']
    | all i j =>
      obtain ⟨_,_,rfl,x,y⟩ := a.all
      obtain ⟨_,_,rfl,x',y'⟩ := b.all
      rw [ih j (Choice.rightSmall _ _ _) _ _ _ _ (eq.more x x') y y']
  · exact (Graph.other k a).symm.trans (Graph.other k b)

theorem unique (f : Graph u e c d) (g : Graph u e c r) : d = r :=
  uniform (fun _ => Iff.rfl) f g

theorem uniquePA (u e c d r : Term n) :
    Proof [] (.imp (graphF u e c d) (.imp (graphF u e c r) (.eq d r))) := by
  apply I.consequence
  intro A ops pa ρ _
  rw [sat,sat_graph,sat,sat_graph,sat]
  exact unique

#print axioms uniquePA
end LTF.H6.Norm
