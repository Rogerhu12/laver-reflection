import LTF.TOP2.BranchCommon

/-!
# One upper history suffices for positivity of the common formula

The lower value comes from the upper graph at the smaller index.
The upper rule puts every member of this lower value in the upper
value. One fixed separation instance on the pair box therefore gives
a graph satisfying mapsTo. This graph proves an existential only.
The witness subsequently extracted from the signed formula can be
different and is the one that has to pass the transfer test.
-/
namespace LTF.TOP2.Branch.FullInput
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.H6.FiniteGraph (Maps holds_maps)
open LTF.H6.Rank (Stage SubsetOf aboveAt)
variable {α : Type} {r : α → α → Prop} {l t V W : α}

def diagonal : Scoped 2 :=
  existsF (conj (mem (fresh 2) (u (1 : Fin 2)))
    (orderedPair (u (0 : Fin 2)) (fresh 2) (fresh 2)))

private theorem atDiagonal {θ : Nat → α} :
    Holds r θ diagonal.body ↔ ∃ i, r i (θ 1) ∧ Pair r (θ 0) i i := by
  simp only [diagonal,holds_ex,holds_conj,holds_mem,holds_pair,read_old,read_new]
  <;> rfl

theorem diagonalMap (rows : G.Rows r)
    (cut : B.Valid r (B.ZAx.sep diagonal.body).form) (sub : SubsetOf r V W) :
    ∃ e, Maps r e V W ∧ ∀ i a, Entry r e i a → i = a := by
  obtain ⟨b,box⟩ := rows.box V
  obtain ⟨e,filter⟩ := separate (p := diagonal.body) cut (fun _ => V) b
  have row (w : α) : r w e ↔ r w b ∧ ∃ i, r i V ∧ Pair r w i i :=
    (filter w).trans (and_congr Iff.rfl (atDiagonal (r := r) (θ := setAt (fun _ => V) 0 w)))
  have read (i a : α) (h : Entry r e i a) : r i V ∧ i = a := by
    obtain ⟨w,hw,p⟩ := h
    obtain ⟨_,j,hj,q⟩ := (row w).mp hw
    obtain ⟨ij,aj⟩ := G.op_unique (r := r) (p := w) (x := i) (y := a)
      (a := j) (b := j) p q
    exact ⟨ij.symm ▸ hj,ij.trans aj.symm⟩
  refine ⟨e,⟨⟨?_,?_⟩,?_⟩,fun i a h => (read i a h).2⟩
  · intro w hw
    obtain ⟨_,i,hi,p⟩ := (row w).mp hw
    exact ⟨i,i,hi,p⟩
  · intro i hi
    obtain ⟨w,hw,p⟩ := box i i hi hi
    exact ⟨i,⟨w,(row w).mpr ⟨hw,i,hi,p⟩,p⟩,fun a h => (read i a h).2⟩
  intro i a h
  obtain ⟨hi,eq⟩ := read i a h
  exact eq ▸ sub i hi

theorem lowerValue (ord : G.Ordinal r t) (lt : r l t) (stage : Stage r t W) :
    ∃ V, Common.SameHistory r l t V W ∧ SubsetOf r V W := by
  obtain ⟨D,H,succ,graph,top,rules⟩ := stage
  obtain ⟨V,left,_⟩ := graph.2 l ((succ l).mpr (.inl lt))
  refine ⟨V,⟨D,H,succ,graph,left,top,rules⟩,?_⟩
  intro x hx
  obtain ⟨j,A,jl,ja,small⟩ := (rules l V left x).mp hx
  exact (rules t W top x).mpr ⟨j,A,ord.1 l lt j jl,ja,small⟩

def Upper (r : α → α → Prop) :=
  ∃ l t W, G.Limit r l ∧ G.Limit r t ∧
    (∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) ∧ r l t ∧ Stage r t W

private theorem atClauses (θ : Nat → α) :
    Holds r θ Common.clauses.body ↔
      G.Limit r (θ 1) ∧ G.Limit r (θ 2) ∧
      (∃ w, r w (θ 1) ∧ ∀ i, r i w ↔ InOmega r i) ∧ r (θ 1) (θ 2) ∧
      Common.SameHistory r (θ 1) (θ 2) (θ 3) (θ 4) ∧ Maps r (θ 5) (θ 3) (θ 4) := by
  simp only [Common.clauses,holds_conj,holds_limit,aboveAt,holds_mem,
    Common.holds_common,holds_maps]
  <;> rfl

private theorem atGoal (θ : Nat → α) :
    Holds r θ Common.goal ↔
      ∃ l t V W e, G.Limit r l ∧ G.Limit r t ∧
        (∃ w, r w l ∧ ∀ i, r i w ↔ InOmega r i) ∧ r l t ∧
        Common.SameHistory r l t V W ∧ Maps r e V W := by
  simp only [Common.goal,Picks.closeNames,B.holds_exF,atClauses]
  <;> rfl

theorem upperIff (rows : G.Rows r) (cut : B.Valid r (B.ZAx.sep diagonal.body).form)
    (θ : Nat → α) : Holds r θ Common.goal ↔ Upper r := by
  rw [atGoal]
  constructor
  · rintro ⟨i,j,X,Y,_,left,right,above,order,⟨D,H,succ,graph,_,top,rules⟩,_⟩
    exact ⟨i,j,Y,left,right,above,order,D,H,succ,graph,top,rules⟩
  rintro ⟨i,j,Y,left,right,above,order,stage⟩
  obtain ⟨X,both,sub⟩ := lowerValue right.1 order stage
  obtain ⟨e,graph,_⟩ := diagonalMap rows cut sub
  exact ⟨i,j,X,Y,e,left,right,above,order,both,graph⟩

#print axioms diagonalMap
#print axioms lowerValue
#print axioms upperIff
end LTF.TOP2.Branch.FullInput
