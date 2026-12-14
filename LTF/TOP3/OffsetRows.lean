import LTF.TOP3.OffsetOrbit

/-!
# Obtaining the two rows before the graph has been chosen

The conclusion at the last index also supplies a literal name for
the penultimate row in the final cut. Neither construction uses a
preexisting embedding graph.
-/
namespace LTF.TOP3.Offset.Family
open LTF.A.Model
open LTF.TOP3.Unit (Row rowDef)
variable {M : Type} [Ops M] [IsPA M] {A : Family M} {t m : M}
  {a : I.Levels} {ρ : Fin 8 → M} {L : G.Level (A.rel t)} {R : Reading a ρ L.mem}

theorem Orbit.prefixOf (O : A.Orbit (S m) t) : A.Orbit m t where
  toFilters := O.toFilters
  bound := le_of_lt (lt_of_lt_of_le (lt_succ_self _) O.bound)
  unit := fun i h => O.unit i (le_of_lt (lt_succ.mpr h))
  next := fun i h => O.next i (le_of_lt (lt_succ.mpr h))

theorem Orbit.rowAt (O : A.Orbit m t) (D : A.Presents L R)
    {i : M} (hi : le i (S m)) : ∃ y, A.cut (S i) y ∧ Row a ρ (A.cut i) y := by
  let B := fun j => Row a ρ (A.cut j)
  let P := fun j => ∃ x, A.cut (S j) x ∧ B j x
  have d : Definable P := by
    have dc := A.dc
    have dr : Definable₂ B := rowDef a ρ A.dc
    unfold Definable P
    apply dp_ex
    exact dp_and (app₂ dc (dt_add (dt_var 1) (dt_const (num 1))) (dt_var 0))
      (app₂ dr (dt_var 1) (dt_var 0))
  refine through i d (O.toFilters.start D) ?_
  intro j lo ih
  obtain ⟨x,old,u⟩ := ih
  exact ⟨A.h x,O.rowStep D (lt_succ.mp (lt_of_lt_of_le lo hi)) old u⟩

#print axioms Orbit.rowAt
end LTF.TOP3.Offset.Family
