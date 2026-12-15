import LTF.TOP3.Realize
import LTF.TOP3.OffsetSubset
import LTF.TOP3.OffsetRank

/-! T3-R. Derive the two rank statements for the same rows used
for the map, retaining the arbitrary internal arithmetic argument. -/
namespace LTF.TOP3.Offset

open Laver.Arith LTF.A.Model LTF.L1
open Family (src dst top)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}

theorem System.ofSubset (C : System D ρ)
    (tests : C.raw.RankTests (top (ρ 0))) : C.Stages := by
  intro V W left right edge
  have d : C.raw.Presents C.level C.read :=
    Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  have one : le (S (num 0)) (src (ρ 0)) := succ_le_of_lt (zero_lt_succ _)
  have it : le (src (ρ 0)) (top (ρ 0)) :=
    le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))
  have jt : le (dst (ρ 0)) (top (ρ 0)) := le_of_lt (lt_succ_self _)
  have sv : Stage.Full C.level.mem V := C.recipe.subset d it left
  have sw : Stage.Full C.level.mem W := C.recipe.subset d jt right
  exact tests.identify d C.recipe.orbit.toFilters C.recipe.highSeparation
    one it jt left right edge sv sw

namespace Display
variable (D : Display) (Γ : Context 8)

/-- Only tests on raw cuts are supplied. There is no named stage,
assignment, critical orbit graph or internal satisfaction set in this input. -/
def Tested :=
  ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 8 → N), SatCtx σ Γ →
    ∃ C : System D σ, C.raw.RankTests (top (σ 0))

theorem ready (tests : D.Tested Γ) :
    Proof Γ D.levels.represented ∧
    Top.Construction D.levels (D.levels.represented :: Γ) := by
  apply D.construct Γ
  intro N _ _ σ ctx
  obtain ⟨C,read⟩ := tests N σ ctx
  exact ⟨C,C.ofSubset read⟩

end Display

#print axioms System.ofSubset
#print axioms Display.ready
end LTF.TOP3.Offset
