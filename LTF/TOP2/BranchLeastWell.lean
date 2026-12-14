import LTF.TOP2.BranchLeastStage

/-!
# Foundation inside the least columns

Any represented falling set can be excluded from the second
coordinates of a bound. Its deletion leaves another bound, so no
member of that set can belong to a least column. This gives G.W
for the top column itself. Applying it to the earlier values of
a history shows that every index below the top lies in that column.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.Rank (Stage SubsetOf subsetAt)
variable {α : Type} {r : α → α → Prop} {t P W D i x : α}

private theorem holdsNot {m : Nat} {θ : Nat → α} (p : Scoped m) :
    Holds r θ (neg p).body ↔ ¬ Holds r θ p.body := Iff.rfl

def avoid : Scoped 2 :=
  let a := u (fresh 2)
  let b := fresh 3
  existsF (existsF (conj (orderedPair (u₂ (0 : Fin 2)) a b)
    (neg (mem b (u₂ (1 : Fin 2))))))

private theorem atAvoid {θ : Nat → α} :
    Holds r θ avoid.body ↔ ∃ a b, Pair r (θ 0) a b ∧ ¬ r b (θ 1) := by
  simp only [avoid,holds_ex,holds_conj,holds_pair,holdsNot,holds_mem,u₂,read_old,read_new]
  <;> rfl

theorem well (big : Bound r t P) (cut : B.Valid r (B.ZAx.sep avoid.body).form)
    (h : Least r t i x) : G.W r x := by
  rintro ⟨d,xd,fall⟩
  obtain ⟨Q,filter⟩ := separate (p := avoid.body) cut (fun _ => d) P
  have row (p : α) : r p Q ↔ r p P ∧ ∃ a b, Pair r p a b ∧ ¬ r b d :=
    (filter p).trans (and_congr Iff.rfl (atAvoid (r := r) (θ := setAt (fun _ => d) 0 p)))
  have read (j y : α) : Entry r Q j y ↔ Entry r P j y ∧ ¬ r y d := by
    constructor
    · rintro ⟨p,hp,pair⟩
      obtain ⟨old,k,z,q,out⟩ := (row p).mp hp
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := p) (x := j) (y := y)
        (a := k) (b := z) pair q
      exact ⟨⟨p,old,pair⟩,out⟩
    rintro ⟨⟨p,hp,pair⟩,out⟩
    exact ⟨p,(row p).mpr ⟨hp,j,y,pair,out⟩,pair⟩
  have good : Bound r t Q := by
    intro a ha j ja z sub
    refine (read a z).mpr ⟨big a ha j ja z (fun y hy => ((read j y).mp (sub y hy)).1),?_⟩
    intro zd
    obtain ⟨y,yd,yz⟩ := fall z zd
    exact ((read j y).mp (sub y yz)).2 yd
  exact ((read i x).mp (h Q good)).2 xd

def missing : Scoped 3 :=
  let j := fresh 3
  let a := u (0 : Fin 3)
  existsF (conj (mem j (u (1 : Fin 3))) (conj (entry (u (2 : Fin 3)) j a)
    (neg (B.EmbeddingFormula.subset j a))))

private theorem atMissing {θ : Nat → α} :
    Holds r θ missing.body ↔
      ∃ j, r j (θ 1) ∧ Entry r (θ 2) j (θ 0) ∧ ¬ SubsetOf r j (θ 0) := by
  simp only [missing,holds_ex,holds_conj,holds_mem,holds_entry,holdsNot,
    subsetAt,read_old,read_new]
  <;> rfl

theorem indexes (rows : G.Rows r) (tr : G.Closed r t)
    (stage : Stage r t W) (wf : G.W r W)
    (cut : B.Valid r (B.ZAx.sep missing.body).form) : SubsetOf r t W := by
  obtain ⟨D,H,succ,graph,top,rules⟩ := stage
  let Bad := fun A => ∃ j, r j t ∧ Entry r H j A ∧ ¬ SubsetOf r j A
  have slice : G.Slice r Bad := by
    intro B
    let θ := setAt (fun _ => t) 2 H
    obtain ⟨C,f⟩ := separate (p := missing.body) cut θ B
    exact ⟨C,fun z => (f z).trans
      (and_congr Iff.rfl (atMissing (r := r) (θ := setAt θ 0 z)))⟩
  intro i hi
  obtain ⟨X,left,_⟩ := graph.2 i ((succ i).mpr (.inl hi))
  apply (rules t W top i).mpr
  refine ⟨i,X,hi,left,?_⟩
  apply Classical.byContradiction
  intro bad
  have xw : r X W := (rules t W top X).mpr ⟨i,X,hi,left,fun _ h => h⟩
  obtain ⟨A,⟨j,hj,atJ,miss⟩,first⟩ :=
    rows.minimum slice (wf.down xw rows) ⟨i,hi,left,bad⟩
  apply miss
  intro k kj
  have kt := tr j hj k kj
  obtain ⟨Y,atK,_⟩ := graph.2 k ((succ k).mpr (.inl kt))
  have ya : r Y A := (rules j A atJ Y).mpr ⟨k,Y,kj,atK,fun _ h => h⟩
  exact (rules j A atJ k).mpr ⟨k,Y,kj,atK,
    Classical.byContradiction (fun no => first Y ya ⟨k,kt,atK,no⟩)⟩

#print axioms well
#print axioms indexes
end LTF.TOP2.Branch.InductiveRank
