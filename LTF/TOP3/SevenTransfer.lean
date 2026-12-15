import LTF.TOP3.Shift
import LTF.TOP3.Matrix
import LTF.TOP2.TableShift

/-!
# Transfer from a fixed lower level and the seven table separations

An image language need only contain every original code. Its table
then gives a partial calculation on the entire original language.
The overlap cut compares that calculation with the literal target.
Preservation of positive entries suffices even for the reverse implication
because a negative answer has an internal code for its negation.
-/
namespace LTF.TOP3.Seven
open LTF.B.ArithGraph (InOmega Entry)
open LTF.B.EmbeddingFormula (tarski)
open LTF.H6.Atomic (Agree Tagged Node)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
open LTF.TOP2 (Language FullTable RankBound rankBound TableSeparation)
variable {α : Type} {r : α → α → Prop}
  {l t n U V W F S T e : α} {h : α → α}

/-- All tests act in the ambient interpretation with parameters in W. -/
structure Tests (r : α → α → Prop) (W : α) (h : α → α) : Prop where
  member : ∀ x y, r x W → r y W → r x y → r (h x) (h y)
  truth : TOP2.TableShift.Carries r W h (tarski (m := 4) 0 1 2 3).body
  read : ∀ s i x, r s W → r i W → r x W →
    Entry r s i x → Entry r (h s) (h i) (h x)

theorem Tests.move (tests : Tests r W h) (hn : r n W) (hv : r V W)
    (hf : r F W) (hs : r S W) (table : FullTable r n V F S) :
    FullTable r (h n) (h V) (h F) (h S) := by
  let θ := fun i : Nat => if i = 0 then n else if i = 1 then V else if i = 2 then F else S
  have inside (i : Nat) : r (θ i) W := by
    unfold θ
    split
    · exact hn
    split
    · exact hv
    split
    · exact hf
    · exact hs
  have test := tests.truth θ inside
  rw [TOP2.holds_tarski,TOP2.holds_tarski] at test
  exact test table

/-- The image may admit additional codes or assignments at other codes.
Only the equations for the original codes enter the overlap cut. -/
theorem restrict {Y : α} (sub : ∀ p, r p F → r p Y)
    (tab : FullTable r n W Y S) : TOP2.Table.Partial r n W F F S := by
  intro p _
  apply TOP2.Table.Clause.each_iff.mpr
  intro c v
  refine ⟨fun _ u => v.child u,?_⟩
  intro s hs
  have eqn := tab.2 s hs
  cases c with
  | equal i j => exact eqn.1 i j p v
  | member i j => exact eqn.2.1 i j p v
  | neg a => exact eqn.2.2.1 a p ⟨sub a v.1,v.2⟩
  | imp a b => exact eqn.2.2.2.1 a b p ⟨sub a v.1,sub b v.2.1,v.2.2⟩
  | all i a => exact eqn.2.2.2.2 i a p ⟨v.1,sub a v.2.1,v.2.2⟩

private theorem number (bound : RankBound r V) (sep : TableSeparation r)
    (empty : ∃ z, B.IsNum r 0 z) (k : Nat) : ∃ z, B.IsNum r k z := by
  induction k with
  | zero => exact empty
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,row⟩ := sep.insert x x V
    have xv := bound.numeral hx
    refine ⟨y,x,hx,fun u => (row u).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
    rcases h with hu|rfl
    · exact bound.closed x xv u hu
    · exact xv

private theorem reflexive (left : G.Limit r l) (src : Stage r l V)
    (sep : TableSeparation r) (empty : ∃ z, B.IsNum r 0 z)
    {i : α} (iv : r i V) : ∃ p, Node r 0 p i i := by
  obtain ⟨z,hz⟩ := empty
  obtain ⟨q,hq,pair⟩ := sep.pairs left src iv iv
  obtain ⟨p,_,tag⟩ := sep.pairs left src ((rankBound left src).numeral hz) hq
  exact ⟨p,q,pair,z,hz,tag⟩

private theorem converse (left : G.Limit r l) (src : Stage r l V)
    (sep : TableSeparation r) (empty : ∃ z, B.IsNum r 0 z)
    (hn : InOmega r n) (lang : Language r n F)
    (source : FullTable r n V F S) (target : FullTable r n W F T)
    {s u : α} (hs : Maps r s n V) (hu : Maps r u n W)
    (send : ∀ p, r p F → Entry r S p s → Entry r T p u) :
    ∀ p, r p F → (Entry r S p s ↔ Entry r T p u) := by
  intro p hp
  refine ⟨send p hp,fun atTarget => Classical.byContradiction fun miss => ?_⟩
  have lower := rankBound left src
  obtain ⟨z,hz⟩ := number lower sep empty 2
  obtain ⟨q,_,pair⟩ := sep.pairs left src (lower.numeral hz) (lang.2 V (lower.generated hn) p hp)
  have tag : Tagged r 2 q p := ⟨z,hz,pair⟩
  have neg := ((source.2 s hs).2.2.1 p q ⟨hp,tag⟩).mpr miss
  exact ((target.2 u hu).2.2.1 p q ⟨hp,tag⟩).mp (send q (source.typed neg).1 neg) atTarget

/-- At an inhabited width choose h s once. At the empty width the
language has no code and the source assignment itself suffices. -/
theorem agree (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (sep : TableSeparation r) (empty : ∃ z, B.IsNum r 0 z)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (tests : Tests r W h) (image : h V = W)
    (act : ∀ x, r x V → Entry r e x (h x))
    (hn : InOmega r n) (lang : Language r n F)
    (source : FullTable r n V F S) (target : FullTable r n W F T) :
    Agree r e n V W F S T := by
  by_cases full : ∃ i, r i n
  · obtain ⟨i,hi⟩ := full
    have lower := rankBound left src
    have upper := rankBound right tgt
    have nw := upper.natural hn
    have fw := lang.inStage (lower.generated hn) upper inside
    have sw := TOP2.TableDomain.inStage source.1 right tgt nw inside fw
    have shifted := tests.move nw inside fw sw source
    rw [fixed n (base.natural hn),image] at shifted
    have code (p : α) (hp : r p F) : h p = p := fixed p (lang.2 U (base.generated hn) p hp)
    have sub (p : α) (hp : r p F) : r p (h F) := by
      have moved := tests.member p F (upper.closed F fw p hp) fw hp
      rw [code p hp] at moved
      exact moved
    have common := TOP2.Table.Partial.compatible lang (restrict sub shifted) target.partialCalc
      ((sep.cuts n W F).overlap F (h S) F T)
    intro s hs
    obtain ⟨low,q,hq⟩ := assignmentLow (lo := fun x => r x W)
      (fun x y hy hx => upper.closed y hy x hx) sw source hs hi
      (reflexive left src sep empty (lower.closed n (lower.natural hn) i hi))
    have read (p : α) (hp : r p F) (entry : Entry r S p s) : Entry r (h S) p (h s) := by
      have row := tests.read S p s sw (upper.closed F fw p hp) low entry
      rw [code p hp] at row
      exact row
    have maps := (shifted.typed (read q (source.typed hq).1 hq)).2
    have send (p : α) (hp : r p F) (entry : Entry r S p s) : Entry r T p (h s) :=
      (common p hp hp hp (h s) maps).mp (read p hp entry)
    refine ⟨h s,maps,?_,converse left src sep empty hn lang source target hs maps send⟩
    intro j hj
    obtain ⟨x,hx,_⟩ := hs.1.2 j hj
    have xv := hs.2 j x hx
    have sent := tests.read s j x low (upper.closed n nw j hj) (upper.closed V inside x xv) hx
    rw [fixed j (base.closed n (base.natural hn) j hj)] at sent
    exact ⟨x,h x,hx,sent,act x xv⟩
  · have none (i : α) : ¬ r i n := fun hi => full ⟨i,hi⟩
    have small := TOP2.language_empty (r := r) (n := n) (F := n) none none
    intro s hs
    have dst : Maps r s n W := ⟨hs.1,fun j _ hx =>
      (none j (TOP2.Update.in_domain hs.1 hx)).elim⟩
    exact ⟨s,dst,fun j hj => (none j hj).elim,
      fun p hp => (none p ((lang.same small p).mp hp)).elim⟩

/-- The transfer field uses the two tables produced by the seven
separations for the very same internal width. -/
theorem widths (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (sep : TableSeparation r) (empty : ∃ z, B.IsNum r 0 z)
    (base : RankBound r U) (fixed : ∀ x, r x U → h x = x)
    (tests : Tests r W h) (image : h V = W)
    (act : ∀ x, r x V → Entry r e x (h x)) : Matrix.Widths r e V W := by
  intro n hn
  obtain ⟨F,S,T,lang,source,target⟩ := TOP2.tablesOfTests left src right tgt hn sep
  exact ⟨F,S,T,lang,source,target,agree left src right tgt inside sep empty base fixed
    tests image act hn lang source target⟩

#print axioms widths
#print axioms restrict
#print axioms agree
end LTF.TOP3.Seven
