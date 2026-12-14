import LTF.TOP2.Interface
import LTF.TOP2.LanguageRange
import LTF.TOP2.TableGroundCuts

/-!
# Common language and two tables from rank and grounded-domain tests

Five separation matrices here are already used in TOP3.Stage.Cuts.
The two additional matrices are the grounded-domain and entry tests.
All seven are required on the same reading, with arbitrary parameters.
Rows and extensionality are separate assumptions.

The input is taken in the context of the six selected objects.
The original internally quantified width is read only afterwards.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (InOmega)
open LTF.H6.Rank (Stage)
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)
variable {α : Type} {r : α → α → Prop} {n V W l t : α}

theorem tablesOfRankCuts (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n)
    (rows : G.Rows r) (extn : Update.SetExt r)
    (five : RangeCut.Five r) (ground : GroundSeparation r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T :=
  tablesOfGroundBoxes ((rankBound left src).generated hn) ((rankBound right tgt).generated hn)
    (RangeCut.box left src hn rows extn five ground.entries)
    (RangeCut.box right tgt hn rows extn five ground.entries) ground

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def RankInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧
      G.Rows r ∧ Update.SetExt r ∧ RangeCut.Five r ∧ GroundSeparation r

theorem hiddenOfRankCuts (input : RankInput a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenUsing (C := fun _ r =>
    G.Rows r ∧ Update.SetExt r ∧ RangeCut.Five r ∧ GroundSeparation r)
    (fun _ _ _ h c _ hn => tablesOfRankCuts h.left h.source h.right h.target hn
      c.1 c.2.1 c.2.2.1 c.2.2.2) input P

theorem componentsOfRankCuts (input : RankInput a Δ) (P : Premises a Δ) :
    Components a Δ :=
  componentsFromChoice (hiddenOfRankCuts input P)

end Interface

#print axioms tablesOfRankCuts
#print axioms Interface.hiddenOfRankCuts
#print axioms Interface.componentsOfRankCuts
end LTF.TOP2
