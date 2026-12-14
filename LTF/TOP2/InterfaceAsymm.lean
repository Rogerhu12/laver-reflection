import LTF.TOP2.InterfaceMotion

/-!
# The stage construction from absence of two-cycles

Both local interpretations use only asymmetry of membership.
The cut for an earlier stage is evaluated inside the actual target.
No minimum principle over the full structure is required.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (InOmega Entry)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {n V W l t : α}

/-- The source language and table are chosen before invoking any
forward action. The width n may be any internal natural. -/
theorem sourceFromAsymm (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r) (prev : Previous r)
    (asymm : ∀ x y, r x y → ¬ r y x)
    (hn : InOmega r n) :
    ∃ F S, Language r n F ∧ FullTable r n V F S := by
  have lower : Data r V := ⟨rankBound left src,rows,extn,cuts⟩
  have upper : Data r W := ⟨rankBound right tgt,rows,extn,cuts⟩
  have localOn (X : α) (hx : r X W) (tr : G.Closed r X) : LocalRows r X :=
    upper.localOn prev asymm right tgt hx tr
  have atV := localOn V inside lower.rank.closed
  obtain ⟨F,lang⟩ := lower.languageOfLocal atV hn
  have low (s : α) (hs : Maps r s n V) : r s V :=
    lower.assignmentOfLocal atV left src hn hs
  have row := stepBelow upper right tgt localOn lower.rank inside hn lang low
  obtain ⟨S,source⟩ := lower.fullOfRow atV hn lang low row
  exact ⟨F,S,lang,source⟩

/-- Take the image of the source table and restrict the language.
The same action works for every internal width. -/
theorem tablesFromAsymm {h : α → α}
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (rows : G.Rows r) (extn : Update.SetExt r) (cuts : Five r) (prev : Previous r)
    (asymm : ∀ x y, r x y → ¬ r y x) (move : Motion r V W h)
    (hn : InOmega r n) :
    ∃ F S T, Interface.Triple r n V W F S T ∧
      ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s := by
  obtain ⟨F,S,lang,source⟩ :=
    sourceFromAsymm left src right tgt inside rows extn cuts prev asymm hn
  obtain ⟨U,base,fixed⟩ := move.fixed
  obtain ⟨T,target,read⟩ := targetOfImage left src right tgt inside cuts.keep
    base fixed move.member move.truth move.image hn lang source
  exact ⟨F,S,T,⟨lang,source,target⟩,read⟩

#print axioms sourceFromAsymm
#print axioms tablesFromAsymm
end LTF.TOP2.RangeCut
