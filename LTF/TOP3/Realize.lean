import LTF.TOP3.Presentation

/-! T3-R. Assemble the candidate at indices S m, S (S m), S (S (S m))
in a PA model. Neither an external length nor a graph on all raw names
is used. The two rank statements remain visible in the interface. -/
namespace LTF.TOP3.Offset

open Laver.Arith LTF.A.Model LTF.L1
open LTF.B.ArithGraph (InOmega)
open LTF.D.Internal.Supply (hide)
open Family (src dst top)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 8 → M} {D : Display}

/-- There is no quotient, representation or table input in this part. -/
structure System (D : Display) (ρ : Fin 8 → M) where
  raw : Family M
  fits : D.Fits ρ raw
  rows : G.Rows (raw.rel (top (ρ 0)))
  recipe : raw.Recipe (ρ 0)

namespace System
variable (C : System D ρ)

def level : G.Level (C.raw.rel (top (ρ 0))) :=
  TOP2.Quotient.levelOfSeparation C.rows C.recipe.highSeparation

def read : Reading D.levels ρ C.level.mem :=
  C.raw.reading (top (ρ 0)) C.level C.fits.guard

include C in
theorem initial :
    sat ρ D.levels.unitRow ∧ sat ρ D.levels.slice ∧ sat ρ D.levels.upward ∧
    sat ρ D.levels.preserves ∧ sat ρ D.levels.invariant := by
  obtain ⟨V,W,e,_,_,_,⟨d,hd,edge⟩,_⟩ :=
    C.raw.output (ρ 0) C.level C.fits.guard C.recipe
  obtain ⟨ht,_,_⟩ := hd
  exact ⟨C.fits.unit edge,C.fits.slice C.recipe ht,D.upward,D.preserves,invariant C.read⟩

/-- This only describes the two sets of members, leaving the names
and the representative of the map to the construction. -/
def Cut (i : M) (V : C.level.World) :=
  ∀ X, C.level.mem X V ↔ ∃ x, C.raw.cut i x ∧ C.read.link x X

def Stages :=
  ∀ V W, C.Cut (src (ρ 0)) V → C.Cut (dst (ρ 0)) W → C.level.mem V W →
    ∃ l t, G.Limit C.level.mem l ∧ G.Limit C.level.mem t ∧
      (∃ w, C.level.mem w l ∧ ∀ i, C.level.mem i w ↔ InOmega C.level.mem i) ∧
      C.level.mem l t ∧ H6.Rank.Stage C.level.mem l V ∧ H6.Rank.Stage C.level.mem t W

theorem body (rank : C.Stages) :
    sat ρ (hide 8 6 (Top.body D.levels)) := by
  obtain ⟨V,W,e,srcCut,dstCut,name,row,maps,move,graph⟩ :=
    C.raw.output (ρ 0) C.level C.fits.guard C.recipe
  have vw : C.level.mem V W := (dstCut V).mpr name
  obtain ⟨l,t,left,right,above,order,u,v⟩ := rank V W srcCut dstCut vw
  have D₀ := Family.presentsOn C.level C.fits.guard C.recipe.orbit.down
  have orbit := C.recipe.orbit.prefixOf
  have step : Unit.Steps C.read (ρ 0) e :=
    orbit.steps D₀ C.recipe.highSeparation graph
  have put := Critical.adjoin (TOP2.Quotient.rows C.level C.recipe.highCuts)
  have boundary : C.read.Boundary W :=
    C.read.boundaryOfRow (cut := C.raw.cut (dst (ρ 0))) row C.fits.copyAt
  exact C.read.fromSteps boundary left right above order u v maps move put step

end System

namespace Display
variable (D : Display) (Γ : Context 8)

/-- The displayed formulas are fixed for the whole PA sequent, while
the semantic witnesses may depend on the environment. -/
def Input :=
   ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 8 → N), SatCtx σ Γ → Nonempty (System D σ)

def Ranked :=
   ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 8 → N), SatCtx σ Γ →
     ∃ C : System D σ, C.Stages

theorem initial (input : D.Input Γ) :
    D.levels.Unit Γ ∧ D.levels.Trim Γ ∧ D.levels.WellFounded Γ ∧
    D.levels.Inclusion Γ ∧ D.levels.Invariant Γ := by
  refine ⟨I.consequence ?_,I.consequence ?_,I.consequence ?_,
    I.consequence ?_,I.consequence ?_⟩ <;> intro N _ _ σ ctx
  · obtain ⟨c⟩ := input N σ ctx
    exact c.initial.1
  · obtain ⟨c⟩ := input N σ ctx
    exact c.initial.2.1
  · exact D.upward
  · exact D.preserves
  · obtain ⟨c⟩ := input N σ ctx
    exact c.initial.2.2.2.2

theorem represented (input : D.Input Γ) : Proof Γ D.levels.represented := by
  obtain ⟨u,s,h,p,i⟩ := D.initial Γ input
  exact D.levels.represent Γ u s h p i

theorem witnesses (ranked : D.Ranked Γ) : Proof Γ (hide 8 6 (Top.body D.levels)) := by
  apply I.consequence
  intro N _ _ σ ctx
  obtain ⟨c,rank⟩ := ranked N σ ctx
  exact c.body rank

/-- Both sequents also apply to the concrete eight-slot context
Pieces.qualified. The conclusion contains no decoding into H6.Pieces.atHeight. -/
theorem construct (ranked : D.Ranked Γ) :
    Proof Γ D.levels.represented ∧
    Top.Construction D.levels (D.levels.represented :: Γ) := by
  refine ⟨D.represented Γ ?_,construction_iff.mpr ((D.witnesses Γ ranked).more _)⟩
  intro N _ _ σ ctx
  obtain ⟨c,_⟩ := ranked N σ ctx
  exact ⟨c⟩

#print axioms initial
#print axioms represented
#print axioms witnesses
#print axioms construct
end Display
end LTF.TOP3.Offset
