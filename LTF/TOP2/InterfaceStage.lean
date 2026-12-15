import LTF.TOP2.InterfaceSource
import LTF.TOP2.LanguageChartsLocal

/-!
# The two tables from the existing stage tests and forward action

The five rows in Five and the previous-stage query are instances
of Stage.Cuts. The minimum principle is used only to rule out a pair
of opposite edges. The source uses local rows on transitive members
of the target. It requires neither local separation on all of W nor
a new rank above W.

The final three parameters before the width are the original
positive membership and Tarski tests and the image of V. The map
used in both tests fixes the same smaller rank. The target is
obtained by restricting the actual image of the chosen source.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (InOmega Entry)
open LTF.B.EmbeddingFormula (tarski)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {n U V W l t : α}

/-- The source language and table are chosen before invoking any
forward action. The width n may be any internal natural. -/
theorem sourceFromStage (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r) (prev : Previous r)
    (reg : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D)
    (hn : InOmega r n) :
    ∃ F S, Language r n F ∧ FullTable r n V F S := by
  have lower : Data r V := ⟨rankBound left src,rows,extn,cuts⟩
  have upper : Data r W := ⟨rankBound right tgt,rows,extn,cuts⟩
  have localOn (X : α) (hx : r X W) (tr : G.Closed r X) : LocalRows r X :=
    upper.localOn prev (asymmOfMinimal rows reg) right tgt hx tr
  have atV := localOn V inside lower.rank.closed
  obtain ⟨F,lang⟩ := lower.languageOfLocal atV hn
  have low (s : α) (hs : Maps r s n V) : r s V :=
    lower.assignmentOfLocal atV left src hn hs
  have row := stepBelow upper right tgt localOn lower.rank inside hn lang low
  obtain ⟨S,source⟩ := lower.fullOfRow atV hn lang low row
  exact ⟨F,S,lang,source⟩

/-- The original Triple is accompanied by the readback law for the
same target, even at assignments outside the image of h. -/
theorem tablesFromStage {h : α → α}
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r) (prev : Previous r)
    (reg : ∀ D, (∃ i, r i D) → ∃ i, r i D ∧ ∀ j, r j i → ¬ r j D)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (member : ∀ x y, r x W → r y W → r x y → r (h x) (h y))
    (truth : TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body)
    (image : h V = W) (hn : InOmega r n) :
    ∃ F S T, Interface.Triple r n V W F S T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  obtain ⟨F,S,lang,source⟩ :=
    sourceFromStage left src right tgt inside rows extn cuts prev reg hn
  obtain ⟨T,target,read⟩ := targetOfImage left src right tgt inside cuts.keep
    base fixed member truth image hn lang source
  exact ⟨F,S,T,⟨lang,source,target⟩,read⟩

#print axioms sourceFromStage
#print axioms tablesFromStage
end LTF.TOP2.RangeCut
