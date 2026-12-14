import LTF.TOP2.Interface
import LTF.TOP2.TableLocal
import LTF.TOP2.LanguageLeast

/-!
# Both tables at the original width from five stage tests and one entry test

The first five matrices are exactly the difference, restriction,
containment, subsets and graph-diagonal tests in the stage construction.
The remaining test is the single formula defining the Step entries.
The row operations and extensionality are separate hypotheses.
-/
namespace LTF.TOP2
open Laver.Arith LTF.A.Model
open LTF.B.ArithGraph (InOmega)
open LTF.H6.Rank (Stage)
open LTF.L1.Rows (env)
open LTF.D.Internal.Supply (hide)
open LTF.TOP3 (Reading)
variable {α : Type} {r : α → α → Prop} {n l t V W : α}

namespace RangeCut

def localMatrices : List B.Fm :=
  [.neg (.mem 0 1),restrict.body,(B.EmbeddingFormula.subset (m := 2) 0 1).body,
    subsets.body,onGraph.body,StepCuts.entries.code.body]

theorem localMatrices_length : localMatrices.length = 6 := rfl

structure Support (r : α → α → Prop) : Prop where
  rows : G.Rows r
  extn : Update.SetExt r
  cuts : Five r
  step : B.Valid r (B.ZAx.sep StepCuts.entries.code.body).form

theorem Support.ofTests (rows : G.Rows r) (extn : Update.SetExt r)
    (sep : ∀ p ∈ localMatrices, B.Valid r (B.ZAx.sep p).form) : Support r := by
  have first := sep (.neg (.mem 0 1)) (.head _)
  have second := sep restrict.body (.tail _ (.head _))
  have third := sep (B.EmbeddingFormula.subset (m := 2) 0 1).body (.tail _ (.tail _ (.head _)))
  have fourth := sep subsets.body (.tail _ (.tail _ (.tail _ (.head _))))
  have fifth := sep onGraph.body (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have sixth := sep StepCuts.entries.code.body
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  exact ⟨rows,extn,⟨first,second,third,fourth,fifth⟩,sixth⟩

/-- The same internal language F is used on both sides. Neither
an inclusion between V and W nor an action on them is required here. -/
theorem tablesOfLocal (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (hn : InOmega r n) (h : Support r) :
    ∃ F S T, Language r n F ∧ FullTable r n V F S ∧ FullTable r n W F T := by
  have d : Data r V := ⟨rankBound left src,h.rows,h.extn,h.cuts⟩
  obtain ⟨F,lang⟩ := d.language h.step hn
  obtain ⟨S,source⟩ := fullTable left src hn h.rows h.extn h.cuts h.step lang
  obtain ⟨T,target⟩ := fullTable right tgt hn h.rows h.extn h.cuts h.step lang
  exact ⟨F,S,T,lang,source,target⟩

end RangeCut

namespace Interface
variable {a : I.Levels} {Δ : Context 14}

def LocalInput (a : I.Levels) (Δ : Context 14) :=
  ∀ (M : Type) [Ops M] [IsPA M] (σ : Fin 14 → M), SatCtx σ Δ →
    ∃ (A : Type) (r : A → A → Prop), Nonempty (Reading a (env 6 σ) r) ∧ RangeCut.Support r

theorem hiddenLocal (input : LocalInput a Δ) (P : Premises a Δ) :
    Proof (widths a Δ) (hide 15 3 (cut a)) :=
  hiddenUsing (C := fun _ r => RangeCut.Support r)
    (fun _ _ _ h tests _ hn =>
      RangeCut.tablesOfLocal h.left h.source h.right h.target hn tests) input P

theorem componentsOfLocal (input : LocalInput a Δ) (P : Premises a Δ) :
    Components a Δ :=
  componentsFromChoice (hiddenLocal input P)

end Interface

#print axioms RangeCut.localMatrices_length
#print axioms RangeCut.Support.ofTests
#print axioms RangeCut.tablesOfLocal
#print axioms Interface.hiddenLocal
#print axioms Interface.componentsOfLocal
end LTF.TOP2
