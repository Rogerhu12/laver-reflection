import LTF.TOP2.BranchTables

/-!
# One upper rank history for the two selected levels

The lower value is specified by an entry of the very graph used
by the upper stage test. Separate the graph at the successor of
the lower index using the existing restriction test. The original
rule still quantifies over every candidate subset in the ambient
structure. Applying that rule to the row itself gives V ∈ W.
-/
namespace LTF.TOP2.Branch.Common
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (functionOn rankRule)
open LTF.B.Fm (Holds setAt)
open LTF.H6.FiniteGraph (FunctionOn holds_functionOn)
open LTF.H6.Rank (Rule Stage ruleAt)
open RangeCut (Five restrict)
variable {α : Type} {r : α → α → Prop} {l t V W : α} {m : Nat}

def SameHistory (r : α → α → Prop) (l t V W : α) :=
  ∃ D H, B.IsSucc r t D ∧ FunctionOn r H D ∧
    Entry r H l V ∧ Entry r H t W ∧ ∀ i A, Entry r H i A → Rule r H i A

def common (a b X Y : Fin m) : Scoped m :=
  let D := u (fresh m)
  let H := fresh (m+1)
  let i := u (fresh (m+2))
  let A := fresh (m+3)
  existsF (existsF (conj (successor (u₂ b) D)
    (conj (functionOn H D) (conj (entry H (u₂ a) (u₂ X))
      (conj (entry H (u₂ b) (u₂ Y))
        (univ (univ (arr (entry (u₂ H) i A) (rankRule (u₂ H) i A)))))))))

theorem holds_common {θ : Nat → α} (a b X Y : Fin m) :
    Holds r θ (common a b X Y).body ↔ SameHistory r (θ a) (θ b) (θ X) (θ Y) := by
  simp only [common,holds_ex,holds_conj,holds_successor,holds_functionOn,holds_entry,
    holds_univ,holds_arr,ruleAt,u₂,read_old,read_new,SameHistory]

private theorem graphAt {θ : Nat → α} :
    Holds r θ restrict.body ↔ ∃ i A, r i (θ 1) ∧ Pair r (θ 0) i A := by
  simp only [restrict,holds_ex,holds_conj,holds_mem,holds_pair,read_new,read_old,u₂]
  <;> rfl

/-- Equality of the two graph domains is never assumed. We build
the smaller domain and its graph from the paid row operations. -/
theorem stages (rows : G.Rows r) (cuts : Five r)
    (ord : G.Ordinal r t) (lt : r l t) (src : SameHistory r l t V W) :
    Stage r l V ∧ Stage r t W ∧ r V W := by
  obtain ⟨D,H,sd,g,left,right,rules⟩ := src
  have inside : r V W := (rules t W right V).mpr ⟨l,V,lt,left,fun _ a => a⟩
  refine ⟨?_,⟨D,H,sd,g,right,rules⟩,inside⟩
  obtain ⟨p,one⟩ := rows.two l l
  obtain ⟨E,add⟩ := rows.join l p
  have se : B.IsSucc r l E := fun i =>
    (add i).trans (or_congr Iff.rfl ((one i).trans ⟨fun e => e.elim id id,Or.inl⟩))
  have small (i : α) (hi : r i E) : r i D := by
    rcases (se i).mp hi with e|rfl
    · exact (sd i).mpr (.inl (ord.1 l lt i e))
    exact (sd _).mpr (.inl lt)
  have closed (i : α) (hi : r i E) (j : α) (ji : r j i) : r j E := by
    rcases (se i).mp hi with e|rfl
    · exact (se j).mpr (.inl (ord.2.1 l lt i e j ji))
    exact (se j).mpr (.inl ji)
  obtain ⟨K,filter⟩ := separate (p := restrict.body) cuts.keep (fun _ => E) H
  have row (w : α) : r w K ↔ r w H ∧ ∃ i A, r i E ∧ Pair r w i A :=
    (filter w).trans (and_congr Iff.rfl (graphAt (r := r) (θ := setAt (fun _ => E) 0 w)))
  have read (i A : α) : Entry r K i A ↔ Entry r H i A ∧ r i E := by
    constructor
    · rintro ⟨w,hw,pair⟩
      obtain ⟨old,j,B,e,other⟩ := (row w).mp hw
      have same := (G.op_unique (r := r) (p := w) (x := i) (y := A)
        (a := j) (b := B) pair other).1
      exact ⟨⟨w,old,pair⟩,same.symm ▸ e⟩
    rintro ⟨⟨w,hw,pair⟩,e⟩
    exact ⟨w,(row w).mpr ⟨hw,i,A,e,pair⟩,pair⟩
  refine ⟨E,K,se,⟨fun w hw => ((row w).mp hw).2,?_⟩,
    (read l V).mpr ⟨left,(se l).mpr (.inr rfl)⟩,?_⟩
  · intro i hi
    obtain ⟨A,a,single⟩ := g.2 i (small i hi)
    exact ⟨A,(read i A).mpr ⟨a,hi⟩,fun B h => single B ((read i B).mp h).1⟩
  intro i A a x
  obtain ⟨e,hi⟩ := (read i A).mp a
  refine (rules i A e x).trans ⟨?_,?_⟩
  · rintro ⟨j,B,ji,b,sub⟩
    exact ⟨j,B,ji,(read j B).mpr ⟨b,closed i hi j ji⟩,sub⟩
  rintro ⟨j,B,ji,b,sub⟩
  exact ⟨j,B,ji,((read j B).mp b).1,sub⟩

#print axioms holds_common
#print axioms stages
end LTF.TOP2.Branch.Common
