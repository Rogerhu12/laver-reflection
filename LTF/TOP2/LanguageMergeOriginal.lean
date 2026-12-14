import LTF.TOP2.LanguageMergeWidth

/-!
# T13 through T17 in the original qualified context

The construction is uniform in the context under the original
six names. It uses only the five existing counter equations from
the first cut. The first cut itself, the limit sequents and the
agreement and critical run have separate owners.
-/
namespace LTF.TOP2.Branch.Merge
open Laver.Arith LTF.A.Model LTF.L1
open LTF.B (Fm)
open LTF.D.Internal.Supply (hide)

theorem allWidths (ss rs ps fs : List Fm) (Γ : Context 8) :
    Interface.Components (levels (display ss rs ps fs) (fixedTerms 4))
      (Fixed.context (display ss rs ps fs) fixedTerms Γ) := by
  apply Interface.componentsFromChoice
  apply I.consequence
  intro M _ _ τ ctx
  let w := display ss rs ps fs
  let Δ := Fixed.context w fixedTerms Γ
  let σ : Fin 14 → M := fun i => τ i.succ
  have e : τ = ext (τ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have rest : SatCtx τ (raiseCtx Δ) := fun _ h => ctx _ (.tail _ h)
  rw [e] at rest
  have prior : SatCtx σ Δ := (raise_iff _).mp rest
  have cut : sat σ (Fixed.batch w fixedTerms) := prior _ (.head _)
  have width : sat τ (Top.width (levels w (fixedTerms 4))) := ctx _ (.head _)
  rw [e] at width ⊢
  exact atWidth ss rs ps fs σ ((sat_and ..).mp cut).2 (τ 0) width

namespace Original
variable (r : I.Lines.Reading) (q : I.Query 8)

def namesAt : Context 14 :=
  Interface.Typed.context6 levelsAt (r.qualified q) (Fixed.batch actual fixedTerms)

theorem tables : Interface.Components levelsAt (namesAt r q) :=
  allWidths [] [] [] [] (levelsAt.represented :: r.qualified q)

theorem T13 : Proof (Interface.widths levelsAt (namesAt r q))
    (hide 15 3 (Interface.cut levelsAt)) :=
  (tables r q).choose

theorem T14 : Proof (Interface.selected levelsAt (namesAt r q)) (Top.typedTables levelsAt) :=
  (tables r q).typed

theorem T15 : Proof (Interface.selected levelsAt (namesAt r q)) (Top.syntaxSet levelsAt) :=
  (tables r q).syntaxSet

theorem T16 : Proof (Interface.selected levelsAt (namesAt r q)) (Top.sourceTable levelsAt) :=
  (tables r q).source

theorem T17 : Proof (Interface.selected levelsAt (namesAt r q)) (Top.targetTable levelsAt) :=
  (tables r q).target

theorem tableProof (agreement :
    Proof (Interface.selected levelsAt (namesAt r q)) (Top.agrees levelsAt)) :
    Top.TableProof levelsAt (namesAt r q) :=
  Interface.tableProof (tables r q) agreement

#print axioms allWidths
#print axioms tables
#print axioms T13
#print axioms T14
#print axioms T15
#print axioms T16
#print axioms T17
#print axioms tableProof
end Original
end LTF.TOP2.Branch.Merge
