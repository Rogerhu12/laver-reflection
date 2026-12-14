import LTF.TOP2.LanguageFullInput
import LTF.TOP2.LanguageLive

/-!
# Reading the same graded branch from one positive address

The program already contains the signs of all the auxiliary entries.
A positive read of any one address supplies arbitrarily late certificates.
The original implication from the four rank fields to the joint table
choice therefore holds over any context on this display.
-/
namespace LTF.TOP2.Branch.FullInput
open Laver.Arith LTF.L1
open LTF.B (Fm)
open LTF.TOP3.Command.Heredity.Expiry (extras)

theorem onAnyContext (ss rs ps : List Fm) (c : Term 8) {Δ : Context 14} :
    Proof Δ (conditional (levels (stream ss rs ps) c)) := by
  let a := levels (stream ss rs ps) c
  let Δ' := Top.targetRank a :: Top.sourceRank a :: Top.rightLimit a :: Top.leftLimit a :: Δ
  have h : Interface.Components a Δ' :=
    tablesOfLimits (axiomsAt ss rs) ps extras c (Δ := Δ') (scheduled ss rs)
      (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))
      (.hyp (.tail _ (.tail _ (.head _))))
      (.hyp (.tail _ (.head _)))
      (.hyp (.head _))
  exact .intro (.intro (.intro (.intro (.gen (.intro h.choose)))))

#print axioms onAnyContext
end LTF.TOP2.Branch.FullInput
