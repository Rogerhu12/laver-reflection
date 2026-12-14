import LTF.TOP3.FiniteBody

/-!
The same three display formulas work for all PA environments.
The empty row needed off the ambient cut follows from the minimality
and covering lemmas already used for the first numeral.
-/
namespace LTF.TOP3.Offset
open Laver.Arith LTF.A.Model LTF.L1
open LTF.L1.Rows (atUn atRel pop un rel)
open Family (top src dst)
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M] {ρ : Fin 8 → M} {D : Display} {A : Family M}

namespace Display
theorem Fits.sliceAt [IsPA M] (f : D.Fits ρ A)
    (good : G.Slice (A.rel (top (ρ 0))) (G.W (A.rel (top (ρ 0)))))
    (empty : ∃ z, ∀ x, ¬ A.rel (top (ρ 0)) x z) :
    sat ρ D.levels.slice := by
  let t := top (ρ 0)
  have g := f.guard
  change sat ρ (.all (.ex (.all (.iff (rel 3 D.levels.edge 0 1)
    (.and (rel 3 D.levels.edge 0 2) (un 3 D.levels.upper 0))))))
  simp only [sat,sat_ex,sat_iff,sat_and,atRel 3,atUn 3,pop 0,pop 1,pop 2]
  intro x
  have select : ∃ z : A.Tag t, ∀ y : A.Tag t, A.rel t y z ↔
      Rows.edge D.levels ρ y.val x ∧ G.W (A.rel t) y := by
    by_cases h : A.cut t x
    · obtain ⟨z,rule⟩ := good ⟨x,h⟩
      refine ⟨z,fun y => (rule y).trans (and_congr ?_ Iff.rfl)⟩
      rw [g.raw]
      exact (A.initial t).edge y ⟨x,h⟩
    · obtain ⟨z,rule⟩ := empty
      refine ⟨z,fun y => ⟨fun e => (rule y e).elim,?_⟩⟩
      rintro ⟨e,_⟩
      rw [g.raw] at e
      exact (h (A.follow t y.property e).1).elim
  obtain ⟨z,rule⟩ := select
  refine ⟨z.val,?_⟩
  intro y
  change Rows.edge D.levels ρ y z.val ↔ Rows.edge D.levels ρ y x ∧ sat (ext y ρ) D.levels.upper
  constructor
  · intro e
    rw [g.raw] at e
    rcases e with ⟨hy,_,e⟩ | ⟨eq,miss⟩
    · have k := (rule ⟨y,hy⟩).mp e
      exact ⟨k.1,(A.typed t g y).mpr ⟨hy,k.2⟩⟩
    · exact (miss (eq.symm ▸ z.property)).elim
  · rintro ⟨e,ok⟩
    obtain ⟨hy,well⟩ := (A.typed t g y).mp ok
    rw [g.raw]
    exact .inl ⟨hy,z.property,(rule ⟨y,hy⟩).mpr ⟨e,well⟩⟩

end Display

variable [IsPA M]

namespace Scheme
variable (C : Scheme D ρ)

include C in
theorem empty : ∃ z, ∀ x, ¬ C.A.rel (top (ρ 0)) x z := by
  obtain ⟨v,_,r⟩ := C.orbit.toFilters.start C.presents
  obtain ⟨Z,h⟩ := Stage.emptyAt (C.catalog.worldRows C.level)
    (C.catalog.minimal C.level) (r.obj C.read)
  obtain ⟨z,w,rfl⟩ := C.level.rep Z
  refine ⟨z,fun x e => ?_⟩
  exact h (C.level.cls x (w.down e C.rows)) (C.level.edge e)

include C in
theorem initial :
    sat ρ D.levels.unitRow ∧ sat ρ D.levels.slice ∧ sat ρ D.levels.upward ∧
    sat ρ D.levels.preserves ∧ sat ρ D.levels.invariant := by
  obtain ⟨d,_,r⟩ := C.orbit.rowAt C.presents (i := dst (ρ 0)) (le_refl _)
  have good := C.A.sliceAt C.catalog.high C.catalog.goodName
  exact ⟨C.fits.unit r.2,C.fits.sliceAt good C.empty,D.upward,D.preserves,invariant C.read⟩

end Scheme

namespace Display
variable (D : Display) (Γ : Context 8)

def FiniteInput :=
  ∀ (N : Type) [Ops N] [IsPA N] (σ : Fin 8 → N), SatCtx σ Γ → Nonempty (Scheme D σ)

theorem initialAt (q : D.FiniteInput Γ) :
    D.levels.Unit Γ ∧ D.levels.Trim Γ ∧ D.levels.WellFounded Γ ∧
    D.levels.Inclusion Γ ∧ D.levels.Invariant Γ := by
  refine ⟨I.consequence ?_,I.consequence ?_,I.consequence ?_,
    I.consequence ?_,I.consequence ?_⟩ <;> intro N _ _ σ ctx
  · obtain ⟨c⟩ := q N σ ctx
    exact c.initial.1
  · obtain ⟨c⟩ := q N σ ctx
    exact c.initial.2.1
  · exact D.upward
  · exact D.preserves
  · obtain ⟨c⟩ := q N σ ctx
    exact c.initial.2.2.2.2

theorem readyAt (q : D.FiniteInput Γ) :
    Proof Γ D.levels.represented ∧
    Top.Construction D.levels (D.levels.represented :: Γ) := by
  obtain ⟨u,s,h,p,i⟩ := D.initialAt Γ q
  have body : Proof Γ (hide 8 6 (Top.body D.levels)) := by
    apply I.consequence
    intro N _ _ σ ctx
    obtain ⟨c⟩ := q N σ ctx
    exact c.body
  exact ⟨D.levels.represent Γ u s h p i,construction_iff.mpr (body.more _)⟩

#print axioms readyAt
end Display
end LTF.TOP3.Offset
