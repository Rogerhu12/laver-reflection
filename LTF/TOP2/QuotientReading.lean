import LTF.TOP2.Interpretation
import LTF.LV.Invariant
import LTF.G.Derive

/-!
# Interpreting the upper quotient from its raw level

Use the existing decoders of the arithmetic well-foundedness and
bisimulation tests on any supplied edge. The raw level is the sole
remaining construction for the reading with those two definitions.

For the old H5 edge the common empty member defeats even reflexivity
of its similarity formula. We record this obstruction separately, so
the construction cannot be silently specialized to that edge.
-/
namespace LTF.TOP2.Interpretation
open Laver.Arith LTF.A.Model
open LTF.L1
variable {M : Type} [Ops M]

theorem realizeRaw (a : I.Levels) (ρ : Fin 8 → M) (L : G.Level (Rows.edge a ρ))
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Realization a ρ where
  level := L
  upper := by
    intro x
    rw [upper]
    exact LV.wellAt a.edge ρ x
  same := by
    intro x y _ _
    rw [same]
    exact LV.simAt a.edge ρ x y

def readingRaw (a : I.Levels) (ρ : Fin 8 → M) (L : G.Level (Rows.edge a ρ))
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : TOP3.Reading a ρ L.mem :=
  (realizeRaw a ρ L upper same).reading

theorem realizeRows (a : I.Levels) (ρ : Fin 8 → M) (rows : G.Rows (Rows.edge a ρ))
    (C : G.Comprehension (Rows.edge a ρ))
    (upper : a.upper = Endpoint.Raw.well a.edge)
    (same : a.sim = Endpoint.Raw.sim a.edge) : Realization a ρ :=
  realizeRaw a ρ ⟨rows,C.cuts⟩ upper same

variable [IsPA M]

/-- Even an arbitrary link to another universe would force similarity
of a typed name with itself. The fixed H5 edge fails that test. -/
theorem noFixedReading {α : Type} (ρ : Fin 8 → M) {r : α → α → Prop}
    (R : TOP3.Reading Endpoint.a ρ r) : False := by
  obtain ⟨X,link⟩ := (R.typed (ρ 0)).mp (LV.upperAt ρ (ρ 0))
  exact LV.noSimAt ρ (ρ 0) (ρ 0) ((R.same link link).mpr rfl)

theorem noFixedRealization (ρ : Fin 8 → M) : ¬ Realization Endpoint.a ρ :=
  fun D => noFixedReading ρ D.reading

theorem noFixedLevel (ρ : Fin 8 → M) : ¬ G.Level (Rows.edge Endpoint.a ρ) :=
  fun L => noFixedRealization ρ (realizeRaw Endpoint.a ρ L rfl rfl)

#print axioms readingRaw
#print axioms realizeRows
#print axioms noFixedReading
#print axioms noFixedLevel
end LTF.TOP2.Interpretation
