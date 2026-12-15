import LTF.TOP2.BranchColumns

/-!
# Building an original history on the full ambient structure

The one-sided relation bound does not specify any values for a
history graph. Local uniqueness is used only among objects occurring
as second coordinates of its last column. Neither a foundation rule
for the index nor general replacement is needed.
-/
namespace LTF.TOP2.Branch.InductiveRank
open LTF.B.ArithGraph (Entry)
open LTF.H6.Rank (Stage)
open LTF.H6.FiniteGraph (FunctionOn)
variable {α : Type} {r : α → α → Prop} {t P W : α}

def LocalExt (r : α → α → Prop) (t P : α) :=
  ∀ X Y, Entry r P t X → Entry r P t Y → (∀ z, r z X ↔ r z Y) → X = Y

def matrices := [trim.body,single.body,graph.body]

private theorem exactAt (top : Column r t t W) {i X : α} (h : Select r t W i X) :
    Column r t i X := by
  rcases h with ⟨_,a⟩|⟨rfl,rfl⟩
  · exact a
  exact top

private theorem unique (big : Bound r t P) (extn : LocalExt r t P)
    (irr : ¬ r t t) {i X Y : α} (a : Select r t W i X) (b : Select r t W i Y) : X = Y := by
  rcases a with ⟨hi,u⟩|⟨rfl,rfl⟩
  · rcases b with ⟨_,v⟩|⟨e,_⟩
    · exact extn X Y (inLast big hi u) (inLast big hi v)
        (fun z => (u z).trans (v z).symm)
    exact (irr (e ▸ hi)).elim
  rcases b with ⟨bad,_⟩|⟨_,e⟩
  · exact (irr bad).elim
  exact e.symm

theorem withColumn (rows : G.Rows r) (trans : G.Closed r t) (irr : ¬ r t t)
    (big : Bound r t P) (extn : LocalExt r t P)
    (pay : ∀ p ∈ matrices, B.Valid r (B.ZAx.sep p).form) :
    ∃ W, Column r t t W ∧ Stage r t W := by
  obtain ⟨B,base,incl,cl⟩ := rows.common t P
  have cols := column big incl cl (pay single.body (.tail _ (.head _)))
  obtain ⟨Z,top⟩ := cols t
  obtain ⟨H,elements,read⟩ := collect rows big incl cl base
    (pay graph.body (.tail _ (.tail _ (.head _)))) Z
  obtain ⟨p,one⟩ := rows.two t t
  obtain ⟨D,add⟩ := rows.join t p
  have succ : LTF.B.IsSucc r t D := fun i =>
    (add i).trans (or_congr Iff.rfl ((one i).trans ⟨fun e => e.elim id id,Or.inl⟩))
  have total (i : α) (hi : r i D) : ∃ X, Entry r H i X := by
    rcases (succ i).mp hi with low|rfl
    · obtain ⟨X,a⟩ := cols i
      exact ⟨X,(read i X).mpr (.inl ⟨low,a⟩)⟩
    exact ⟨Z,(read _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  have graphOn : FunctionOn r H D := by
    constructor
    · intro w hw
      obtain ⟨i,X,pair,test⟩ := elements w hw
      exact ⟨i,X,(succ i).mpr (test.imp And.left And.left),pair⟩
    intro i hi
    obtain ⟨X,a⟩ := total i hi
    exact ⟨X,a,fun Y b => unique big extn irr ((read i X).mp a) ((read i Y).mp b)⟩
  refine ⟨Z,top,D,H,succ,graphOn,(read t Z).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i X entry x
  have here := (read i X).mp entry
  have low : r i t ∨ i = t := here.imp And.left And.left
  refine ((exactAt top here x).trans (fixed trans big (pay trim.body (.head _)) low)).trans ⟨?_,?_⟩
  · rintro ⟨j,ji,sub⟩
    have small : r j t := low.elim (fun h => trans i h j ji) (fun e => e ▸ ji)
    obtain ⟨Y,b⟩ := total j ((succ j).mpr (.inl small))
    have row := exactAt top ((read j Y).mp b)
    exact ⟨j,Y,ji,b,fun y hy => (row y).mpr (sub y hy)⟩
  rintro ⟨j,Y,ji,b,sub⟩
  have row := exactAt top ((read j Y).mp b)
  exact ⟨j,ji,fun y hy => (row y).mp (sub y hy)⟩

theorem stage (rows : G.Rows r) (trans : G.Closed r t) (irr : ¬ r t t)
    (big : Bound r t P) (extn : LocalExt r t P)
    (pay : ∀ p ∈ matrices, B.Valid r (B.ZAx.sep p).form) :
    ∃ W, Stage r t W := by
  obtain ⟨W,_,h⟩ := withColumn rows trans irr big extn pay
  exact ⟨W,h⟩

#print axioms withColumn
#print axioms stage
end LTF.TOP2.Branch.InductiveRank
