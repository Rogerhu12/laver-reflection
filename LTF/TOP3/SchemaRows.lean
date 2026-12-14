import LTF.TOP3.SchemaGap

/-! T3-R. Exclusions in the original selected context, with no
assumption on which references were used. Source positions may
be nonstandard. All size checks compare actual singleton codes. -/
namespace LTF.TOP3.High.Schema
open LTF.A.Model LTF.H6
open LTF.B (ZAx Fm)
variable {M : Type} [Ops M] [IsPA M] {p : Fm} {z : ZAx} {σ : Fin 8 → M}

theorem exclude (sel : SatCtx σ Pieces.selected)
    (small : RowHeight.literal z < B.tapeCode (tail 0))
    (bad : ¬ Pieces.Good (num z.form.code : M)) :
    ¬ Contains (σ 5) z := by
  let ρ : Fin 6 → M := fun i => σ i.succ.succ
  have split : σ = ext (σ 0) (ext (σ 1) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [split] at sel
  obtain ⟨ctx,c,eq,ok,_⟩ := (selected_iff ρ _ _).mp sel
  rw [eq] at ctx
  exact fun h => noSmallRow ctx ok (h.smaller small bad)

theorem noSparse (sel : SatCtx σ Pieces.selected)
    (small : RowHeight.literal (.sep p) < B.tapeCode (tail 0)) (sp : Sparse M p) :
    ¬ Contains (σ 5) (.sep p) :=
  exclude sel small sp.bad

theorem noOmission (sel : SatCtx σ Pieces.selected)
    (small : RowHeight.literal (.repl p) < B.tapeCode (tail 0)) (miss : Misses M p) :
    ¬ Contains (σ 5) (.repl p) :=
  exclude sel small miss.bad

theorem exclusions (sel : SatCtx σ Pieces.selected) :
    ¬ Contains (σ 5) (.sep (.neg (.eq 0 1))) ∧
    ¬ Contains (σ 5) (.sep (.mem 1 0)) ∧
    ¬ Contains (σ 5) (.sep (.neg (B.emptyAt 0))) ∧
    ¬ Contains (σ 5) (.repl (B.succAt 0 1)) :=
  ⟨noSparse sel RowHeight.differenceSmall (difference M),
    noSparse sel RowHeight.aboveZeroSmall (aboveZero M),
    noSparse sel RowHeight.nonemptySmall (nonempty M),
    noOmission sel RowHeight.successorSmall (successor M)⟩

#print axioms noSparse
#print axioms noOmission
#print axioms exclusions
end LTF.TOP3.High.Schema
