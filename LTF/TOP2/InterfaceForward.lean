import LTF.TOP2.TableTransport
import LTF.TOP2.TableUnique

/-!
# Full agreement from membership and the Tarski test

The image assignment is chosen before the formula. Both the
assignment graph and its truth values are recovered using Motion.
There is no graph-entry preservation hypothesis.

In the notation of Offset.Scheme.body use the same R and move as
in InterfaceWidths. The expression

    R.widthsFromMotion ll a ltm b vw move act

has the type of Matrix.Widths. Only the action of the named graph on
V is required in addition to Motion. When the target is already
named by the PA cut, R.agreementFromMotion also uses the existing
disagreement query to identify it with the restricted image.
-/
namespace LTF.TOP2.RangeCut.StageRows
open LTF.B.ArithGraph (Entry InOmega)
open LTF.H6.Atomic (Agree Tagged)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {h : α → α}
    {l t n V W e F S T : α} (rows : StageRows r)
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (move : Motion r V W h)
include rows left src right tgt inside move

/-- Both positive and negative answers use h s itself. -/
theorem assignmentAndTruth (hn : InOmega r n) (triple : Interface.Triple r n V W F S T)
    (image : ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s) (s : α)
    (maps : Maps r s n V) :
    Maps r (h s) n W ∧
    (∀ i x, Entry r s i x → Entry r (h s) i (h x)) ∧
    ∀ p, r p F → (Entry r S p s ↔ Entry r T p (h s)) := by
  obtain ⟨lang,source,target⟩ := triple
  obtain ⟨valid,pairs⟩ := rows.assignmentImage left src right tgt inside move hn maps
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  have fw := lang.inStage ((rankBound left src).generated hn) d.rank inside
  have sw := TableDomain.inStage source.1 right tgt (d.rank.natural hn) inside fw
  have send {p : α} (yes : Entry r S p s) : Entry r T p (h s) :=
    (move.answer d inside hn fw sw lang source target image maps yes).2.2
  refine ⟨valid,pairs,?_⟩
  intro p hp
  refine ⟨fun yes => send yes,fun hit => Classical.byContradiction ?_⟩
  intro miss
  let K := d.kit
  let q := K.pair (K.num 2) p
  have tag : Tagged r 2 q p := ⟨K.num 2,numeral K 2,K.pair_ok (K.num 2) p⟩
  have no := ((source.2 s maps).2.2.1 p q ⟨hp,tag⟩).mpr miss
  exact ((target.2 _ valid).2.2.1 p q ⟨hp,tag⟩).mp (send no) hit

variable (act : ∀ x, r x V → Entry r e x (h x))
include act

theorem agreeOfMotionImage (hn : InOmega r n) (triple : Interface.Triple r n V W F S T)
    (image : ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s) :
    Agree r e n V W F S T := by
  intro s maps
  obtain ⟨valid,pairs,same⟩ :=
    rows.assignmentAndTruth left src right tgt inside move hn triple image s maps
  refine ⟨h s,valid,?_,same⟩
  intro i hi
  obtain ⟨x,a,_⟩ := maps.1.2 i hi
  exact ⟨x,h x,a,pairs i x a,act x (maps.2 i x a)⟩

theorem widthsFromMotion :
    ∀ n, InOmega r n → ∃ F S T, Language r n F ∧
      FullTable r n V F S ∧ FullTable r n W F T ∧ Agree r e n V W F S T := by
  intro n hn
  obtain ⟨F,S,T,triple,image⟩ := rows.choose left src right tgt inside move hn
  exact ⟨F,S,T,triple.1,triple.2.1,triple.2.2,
    rows.agreeOfMotionImage left src right tgt inside move act hn triple image⟩

/-- The independent PA agreement test uses the original F, S and T. -/
theorem agreementFromMotion (conflict : Disagreement r) (hn : InOmega r n)
    (triple : Interface.Triple r n V W F S T) : Agree r e n V W F S T := by
  obtain ⟨U,base,fixed⟩ := move.fixed
  obtain ⟨A,target,image⟩ := targetOfImage left src right tgt inside rows.cuts.keep
    base fixed move.member move.truth move.image hn triple.1 triple.2.1
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  have same := d.fullUnique conflict (triple.1.2 W (d.rank.generated hn))
    triple.1 target triple.2.2
  apply rows.agreeOfMotionImage left src right tgt inside move act hn triple
  exact same ▸ image

#print axioms assignmentAndTruth
#print axioms agreeOfMotionImage
#print axioms widthsFromMotion
#print axioms agreementFromMotion
end LTF.TOP2.RangeCut.StageRows
