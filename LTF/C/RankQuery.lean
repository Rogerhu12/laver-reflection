import LTF.C.CommonRank
import LTF.C.ProductTotal

/-! Use the same right factor 115 throughout. A witness to a positive
product query has both coordinates in a single rank. Conversely, two
coordinate edges need not come from the same rank, even when the cut
object is the same. CommonRank.derive handles this case. -/
namespace LTF.C.Hilbert.RankQuery
open Formula CommonRank
open Descent (edge)
open Stage (elt mul)
open Height (D inSquare pairAt cell tests)
open HeightFibres (common)

set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def payload := conj (pairAt 13) (edge 110 17 13)
private def body := conj (pieceAt 115 126 17) (conj (inSquare 126) payload)
private def aligned := ex 126 (ex 17 (ex 13 body))
private def q := query 110 115
private def visible := SegmentQuery.query 110
private def hit := SegmentQuery.hit 110
private def ctx := [chain,coords 115]

private def toAligned : Tree (imp q aligned) := Alpha.sound 9 q aligned (by decide +kernel)
private def ofAligned : Tree (imp aligned q) := Alpha.sound 9 aligned q (by decide +kernel)

private def agreed : Seq ctx (iff common joint) :=
  ((Seq.mp.liftTree CommonRank.derive).mp Seq.top.weak).mp Seq.top

private def project : Seq ctx (imp q visible) := by
  apply Seq.intro
  have a : Seq (q::ctx) aligned := (Seq.mp.liftTree toAligned).mp Seq.top
  apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
  let Γ := [body,ex 13 body,ex 17 (ex 13 body),q,chain,coords 115]
  have h : Seq Γ body := Seq.top
  have t : Seq Γ joint := Seq.witness 126 (Seq.pair h.first h.second.first)
  have w := agreed.second.weak.weak.weak.weak.mp t
  exact Seq.witness 17 (Seq.witness 13 (Seq.pair w h.second.second))

private def lift : Seq ctx (imp visible q) := by
  apply Seq.intro
  apply (Seq.mp.liftTree ofAligned).mp
  have h : Seq (visible::ctx) visible := Seq.top
  apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
  apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
  let Γ := hit::ex 13 hit::visible::ctx
  have d : Seq Γ hit := Seq.top
  have u := agreed.first.weak.weak.weak.mp d.first
  apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide +kernel)
  have x : Seq (together 126::Γ) (together 126) := Seq.top
  exact Seq.witness 126 (Seq.witness 17 (Seq.witness 13
    (Seq.pair x.first (Seq.pair x.second d.second.weak))))

def equivalent : Tree (imp (coords 115) (imp chain (all 15 (all 16 (iff q visible))))) := by
  have u := Seq.gen 16 (Seq.pair project lift) (fresh (by decide +kernel))
  exact (Seq.gen 15 u (fresh (by decide +kernel))).intro.intro.proof

private def equivalence := all 15 (all 16 (iff q visible))
private def test (p : Formula) := tests D (iff (cell 112) p)

private def rewriteTests : Tree (imp equivalence (iff (test q) (test visible))) := by
  have a : Seq [test q,equivalence] (test visible) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    let Γ := [inSquare D,test q,equivalence]
    have h : Seq Γ (test q) := Seq.top.weak
    have t : Seq Γ equivalence := Seq.top.weak.weak
    have x := h.spec.spec.mp Seq.top
    have y := t.spec.spec
    exact Seq.pair (Seq.intro (y.first.weak.mp (x.first.weak.mp Seq.top)))
      (Seq.intro (x.second.weak.mp (y.second.weak.mp Seq.top)))
  have b : Seq [test visible,equivalence] (test q) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    let Γ := [inSquare D,test visible,equivalence]
    have h : Seq Γ (test visible) := Seq.top.weak
    have t : Seq Γ equivalence := Seq.top.weak.weak
    have x := h.spec.spec.mp Seq.top
    have y := t.spec.spec
    exact Seq.pair (Seq.intro (y.second.weak.mp (x.first.weak.mp Seq.top)))
      (Seq.intro (x.second.weak.mp (y.first.weak.mp Seq.top)))
  exact (Seq.pair a.intro b.intro).intro.proof

def columnLaw : Tree (imp law (imp (coords 115) (imp chain (ColumnProof.law 115)))) := by
  let both := conj (elt 110) (elt 115)
  let Γ := [both,chain,coords 115,law]
  have t : Seq Γ law := Seq.top.weak.weak.weak
  have c : Seq Γ (coords 115) := Seq.top.weak.weak
  have u : Seq Γ (imp both (all 112 (iff (mul 110 115 112) (acts 110 115 112)))) :=
    t.spec.inst 115 (by decide +kernel)
  have y := (u.mp Seq.top).spec
  have e := ((Seq.mp.liftTree equivalent).mp c).mp Seq.top.weak
  have d := (Seq.mp.liftTree rewriteTests).mp e
  have a : Seq (mul 110 115 112::Γ) (ColumnProof.acts 110 112) := by
    have r := y.first.weak.mp (Seq.top : Seq (mul 110 115 112::Γ) (mul 110 115 112))
    exact Seq.pair r.first (d.first.weak.mp r.second)
  have b : Seq (ColumnProof.acts 110 112::Γ) (mul 110 115 112) := by
    have r : Seq (ColumnProof.acts 110 112::Γ) (ColumnProof.acts 110 112) := Seq.top
    exact y.second.weak.mp (Seq.pair r.first (d.second.weak.mp r.second))
  have v := Seq.gen 112 (Seq.pair a.intro b.intro) (fresh (by decide +kernel))
  exact (Seq.gen 110 v.intro (fresh (by decide +kernel))).intro.intro.intro.proof

def onCarrier := ProductTotal.onCarrier (acts 110 111 112)
def total : Tree (imp law (imp onCarrier Stage.total)) :=
  ProductTotal.assemble (query 110 111) (by decide +kernel) (by decide +kernel) rfl

#check columnLaw
#print axioms columnLaw
#print axioms total
end LTF.C.Hilbert.RankQuery
