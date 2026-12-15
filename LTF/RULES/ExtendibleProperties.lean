import LTF.RULES.ExtendibleTables

/-! A finite property of the selected prefix can be tested at one
uniform future cutoff. The cutoff is fixed before selecting any later
table. All collection remains internal to the PA model. -/
namespace LTF.RULES.ExtendibleTables
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → M → Prop} {Q : M → Prop} {k : M}

/-- A property which is invariant under agreement on the fixed prefix
survives the actual internal finite-prefix compactness argument. -/
theorem withProperty
    (dp : Definable₂ P) (closed : Closed P) (dq : Definable Q)
    (agree : ∀ t u, Prefix k t u → (Q t ↔ Q u))
    (inhabited : ∀ cut, ∃ t, P cut t ∧ Q t) :
    ∃ t, lt t (pow (num 2) k) ∧ Extendible P k t ∧ Q t := by
  let F := fun cut t => P cut t ∧ Q t
  have defined : Definable₂ F := by
    unfold Definable₂ F
    exact dp_and (app₂ dp (dt_var 0) (dt_var 1))
      (app₁ dq (dt_var 1))
  have down : Closed F := fun small good => ⟨closed small good.1,good.2⟩
  obtain ⟨t,small,stable⟩ := boundedPrefix defined down inhabited k
  obtain ⟨u,good,matching⟩ := stable k (le_refl k)
  exact ⟨t,small,stable.map (fun _ _ value => value.1),
    (agree t u matching).mpr good.2⟩

/-- If no bounded extendible prefix has the specified property,
one actual finite cutoff excludes that property in every later table.
This is stronger than a separate cutoff chosen after each table. -/
theorem eventuallyExcluded
    (dp : Definable₂ P) (closed : Closed P) (dq : Definable Q)
    (agree : ∀ t u, Prefix k t u → (Q t ↔ Q u))
    (excluded : ∀ t, lt t (pow (num 2) k) →
      Extendible P k t → ¬ Q t) :
    ∃ bound, ∀ cut, le bound cut → ∀ t, P cut t → ¬ Q t := by
  apply Classical.byContradiction
  intro noBound
  have inhabited : ∀ cut, ∃ t, P cut t ∧ Q t := by
    intro cut
    apply Classical.byContradiction
    intro missing
    apply noBound
    refine ⟨cut,?_⟩
    intro later above t good property
    exact missing ⟨t,closed above good,property⟩
  obtain ⟨t,small,stable,property⟩ :=
    withProperty dp closed dq agree inhabited
  exact excluded t small stable property

#print axioms withProperty
#print axioms eventuallyExcluded
end LTF.RULES.ExtendibleTables
