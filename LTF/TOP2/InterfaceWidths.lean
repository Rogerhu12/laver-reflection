import LTF.TOP2.InterfaceMotion
import LTF.TOP2.TableUnique

/-!
# Reading a chosen target and handling an independently named target

The result of StageRows.widths is the expansion of TOP3.Matrix.Widths.
At the call site in Offset.Scheme.body, use the following expressions
in the common context of the two histories and the single action f.

    let cuts := S.catalog.stageCuts S.level
    have R : TOP2.RangeCut.StageRows S.level.mem :=
      ⟨rows,fun {_ _} d => S.level.extensional d,
        ⟨cuts .difference,cuts .restrict,cuts .contained,
          cuts .subsets,cuts .onGraph⟩,cuts .previous,reg⟩
    have move : TOP2.RangeCut.Motion S.level.mem V W f :=
      ⟨⟨U,base,stops⟩,tests.member,tests.truth,image⟩
    have widths : Matrix.Widths S.level.mem e V W :=
      R.widths ll a ltm b vw move tests.read act

When F, S and T have already been selected by the original PA cut,
StageRows.agreementAt additionally uses cuts .disagreement. Neither
entry point requires a separate list of table separation matrices.
-/
namespace LTF.TOP2.RangeCut
open LTF.B.ArithGraph (Entry InOmega)
open LTF.H6.Atomic (Agree Node Tagged)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {l t n V W e F S T : α} {h : α → α}

private theorem bothWays (d : Data r W) {s u : α} (hs : Maps r s n V)
    (hu : Maps r u n W) (src : FullTable r n V F S) (tgt : FullTable r n W F T)
    (send : ∀ p, r p F → Entry r S p s → Entry r T p u) :
    ∀ p, r p F → (Entry r S p s ↔ Entry r T p u) := by
  intro p hp
  refine ⟨send p hp,fun hit => Classical.byContradiction ?_⟩
  intro miss
  let K := d.kit
  let q := K.pair (K.num 2) p
  have tag : Tagged r 2 q p := ⟨K.num 2,numeral K 2,K.pair_ok (K.num 2) p⟩
  have neg := ((src.2 s hs).2.2.1 p q ⟨hp,tag⟩).mpr miss
  have yes := send q (src.typed neg).1 neg
  exact ((tgt.2 u hu).2.2.1 p q ⟨hp,tag⟩).mp yes hit

/-- At a nonempty width the equation for i = i is an entry at s.
Its membership in S gives the bound on s, and sending it to T
establishes that h s is a genuine assignment in the target. -/
private theorem positive (d : Data r W) {i s : α}
    (src : FullTable r n V F S) (sw : r S W) (hi : r i n) (hs : Maps r s n V) :
    r s W ∧ ∃ q, Entry r S q s := by
  obtain ⟨x,hx,_⟩ := hs.1.2 i hi
  let K := d.kit
  let q := K.pair (K.num 0) (K.pair i i)
  have eq : Node r 0 q i i :=
    ⟨K.pair i i,K.pair_ok i i,K.num 0,numeral K 0,K.pair_ok (K.num 0) (K.pair i i)⟩
  have hit := ((src.2 s hs).1 i i q ⟨hi,hi,eq⟩).mpr ⟨x,x,hx,hx,rfl⟩
  refine ⟨?_,q,hit⟩
  obtain ⟨w,hw,pair⟩ := hit
  exact (d.components (d.rank.closed S sw w hw) pair).2

namespace StageRows
variable (rows : StageRows r)
    (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (move : Motion r V W h)
    (read : ∀ s i x, r s W → r i W → r x W → Entry r s i x → Entry r (h s) (h i) (h x))
    (act : ∀ x, r x V → Entry r e x (h x))
include rows left src right tgt inside move read act

theorem agreementOfImage (hn : InOmega r n) (triple : Interface.Triple r n V W F S T)
    (image : ∀ p s, Entry r T p s ↔ r p F ∧ Entry r (h S) p s) :
    Agree r e n V W F S T := by
  obtain ⟨lang,source,target⟩ := triple
  obtain ⟨U,base,fixed⟩ := move.fixed
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  by_cases full : ∃ i, r i n
  · obtain ⟨i,hi⟩ := full
    have nw := d.rank.natural hn
    have fw := lang.inStage ((rankBound left src).generated hn) d.rank inside
    have sw := TableDomain.inStage source.1 right tgt nw inside fw
    intro s hs
    obtain ⟨low,q,yes⟩ := positive d source sw hi hs
    have send (p : α) (hp : r p F) (atSource : Entry r S p s) : Entry r T p (h s) := by
      have sent := read S p s sw (d.rank.closed F fw p hp) low atSource
      rw [fixed p (lang.2 U (base.generated hn) p hp)] at sent
      exact (image p _).mpr ⟨hp,sent⟩
    have maps := (target.typed (send q (source.typed yes).1 yes)).2
    refine ⟨h s,maps,?_,bothWays d hs maps source target send⟩
    intro j hj
    obtain ⟨x,hx,_⟩ := hs.1.2 j hj
    have xv := hs.2 j x hx
    have sent := read s j x low (d.rank.closed n nw j hj) (d.rank.closed V inside x xv) hx
    rw [fixed j (base.closed n (base.natural hn) j hj)] at sent
    exact ⟨x,h x,hx,sent,act x xv⟩
  · have none (i : α) : ¬ r i n := fun hi => full ⟨i,hi⟩
    have small := language_empty (r := r) (n := n) (F := n) none none
    intro s hs
    have maps : Maps r s n W := ⟨hs.1,fun j _ a =>
      (none j (Update.in_domain hs.1 a)).elim⟩
    exact ⟨s,maps,fun j hj => (none j hj).elim,
      fun p hp => (none p ((lang.same small p).mp hp)).elim⟩

/-- For an already named target, the disagreement query identifies it
with the restricted image. The same T serves in the conclusion. -/
theorem agreementAt (conflict : Disagreement r) (hn : InOmega r n)
    (triple : Interface.Triple r n V W F S T) : Agree r e n V W F S T := by
  obtain ⟨U,base,fixed⟩ := move.fixed
  obtain ⟨A,target,image⟩ := targetOfImage left src right tgt inside rows.cuts.keep
    base fixed move.member move.truth move.image hn triple.1 triple.2.1
  have d : Data r W := ⟨rankBound right tgt,rows.rows,rows.extn,rows.cuts⟩
  have same := d.fullUnique conflict (triple.1.2 W (d.rank.generated hn))
    triple.1 target triple.2.2
  apply rows.agreementOfImage left src right tgt inside move read act hn triple
  exact same ▸ image

/-- This result is definitionally TOP3.Matrix.Widths r e V W. -/
theorem widths :
    ∀ n, InOmega r n → ∃ F S T, Language r n F ∧
      FullTable r n V F S ∧ FullTable r n W F T ∧ Agree r e n V W F S T := by
  intro n hn
  obtain ⟨F,S,T,triple,image⟩ := rows.choose left src right tgt inside move hn
  exact ⟨F,S,T,triple.1,triple.2.1,triple.2.2,
    rows.agreementOfImage left src right tgt inside move read act hn triple image⟩

end StageRows
#print axioms StageRows.agreementOfImage
#print axioms StageRows.agreementAt
#print axioms StageRows.widths
end LTF.TOP2.RangeCut
