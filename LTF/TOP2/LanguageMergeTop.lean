import LTF.TOP2.LanguageMergeOriginal

/-!
# Consuming both full satisfaction tables in the original top construction

The first twelve sequents use the six names in P. The only table
input remaining after those sequents is agreement at the chosen triple.
The four witnesses of the critical run and the arithmetic readback
still have the original types. Both applications use Top.top.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.L1
open LTF.I.Lines (Reading)
open LTF.B (Fm)
open LTF.TOP2.Interface.Typed (context6)
open LTF.D.Internal.Supply (hide)

structure FirstTwelve (a : I.Levels) (Γ : Context 8) (P : Form 14) : Prop where
  choose : Proof (a.represented :: Γ) (hide 8 6 P)
  fields : Interface.Premises a (context6 a Γ P)
  boundary : Proof (context6 a Γ P) (Rows.un 6 a.raw 1)
  history : Proof (context6 a Γ P) (Top.name a)
  natural : Proof (context6 a Γ P) (Top.natK a)
  beyond : Proof (context6 a Γ P) (Top.beyond a)
  ordered : Proof (context6 a Γ P) (Top.ordered a)
  maps : Proof (context6 a Γ P) (Top.functionGraph a)

private theorem applyTop (r : Reading) (q : I.Query 8) {a : I.Levels} {P : Form 14}
    (first : FirstTwelve a (r.qualified q) P)
    (tables : Top.TableProof a (context6 a (r.qualified q) P))
    (run : Top.RunProof a (context6 a (r.qualified q) P))
    (window : Proof r.selected Clock.visit)
    (decode : Proof r.selected (.imp (.and Clock.visit (hide 8 6 (Top.body a)))
      (r.level.inst Reading.height))) : r.Top q a := by
  have h := first.fields
  exact Top.top a r q
    ⟨P,first.choose,h.labels,first.boundary,first.history,first.natural,h.left,h.right,
      first.beyond,first.ordered,h.source,h.target,first.maps,tables,run⟩ window decode

/-- Any first cut using this program can supply the five premises
from its domain, limits and ranks. All seven table tests are internal. -/
theorem originalTop (ss rs ps more : List Fm) (c : Term 8)
    (r : Reading) (q : I.Query 8) (P : Form 14)
    (first : FirstTwelve (levels (output ss rs ps more) c) (r.qualified q) P)
    (agreement : Proof (Interface.selected (levels (output ss rs ps more) c)
      (context6 (levels (output ss rs ps more) c) (r.qualified q) P))
      (Top.agrees (levels (output ss rs ps more) c)))
    (run : Top.RunProof (levels (output ss rs ps more) c)
      (context6 (levels (output ss rs ps more) c) (r.qualified q) P))
    (window : Proof r.selected Clock.visit)
    (decode : Proof r.selected (.imp (.and Clock.visit
      (hide 8 6 (Top.body (levels (output ss rs ps more) c))))
      (r.level.inst Reading.height))) :
    r.Top q (levels (output ss rs ps more) c) :=
  applyTop r q first (Interface.tableProof
    (onOriginal ss rs ps more c r q P first.fields) agreement) run window decode

/-- At the concrete six names the table proof uses the unconditional
T13 through T17 of Original, including the case of an idle program. -/
theorem Original.top (r : Reading) (q : I.Query 8)
    (first : FirstTwelve levelsAt (r.qualified q) (Fixed.batch actual fixedTerms))
    (agreement : Proof (Interface.selected levelsAt (Original.namesAt r q))
      (Top.agrees levelsAt))
    (run : Top.RunProof levelsAt (Original.namesAt r q))
    (window : Proof r.selected Clock.visit)
    (decode : Proof r.selected (.imp (.and Clock.visit (hide 8 6 (Top.body levelsAt)))
      (r.level.inst Reading.height))) : r.Top q levelsAt :=
  applyTop r q first (Original.tableProof r q agreement) run window decode

#print axioms originalTop
#print axioms Original.top
end LTF.TOP2.Branch.Merge
