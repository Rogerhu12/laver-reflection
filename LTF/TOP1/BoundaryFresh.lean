import LTF.TOP1.BoundaryCriterion

/-! T1-R: a raw W cannot itself be an old upper image in a
well-founded reading with singleton rows. This is a constraint on
the same six names, before any satisfaction or critical run proof. -/
namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.I (Levels)
open LTF.L1.Rows (un rel env atUn atRel pop)
variable {M : Type} [Ops M]

theorem noSelfFromSingleton {α : Type} {E : α → α → Prop} {w : α}
    (single : ∃ s, G.Double E w w s) (good : G.W E w) : ¬ E w w := by
  intro loop
  obtain ⟨s,h⟩ := single
  apply good
  refine ⟨s,(h w).mpr (.inl rfl),?_⟩
  intro v hv
  have eq : v = w := Or.elim ((h v).mp hv) id id
  subst v
  exact ⟨w,(h w).mpr (.inl rfl),loop⟩

theorem boundaryNotOldAt (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (upper : sat (ext (σ 1) (env 6 σ)) a.upper)
    (single : ∃ s, G.Double (Rows.edge a (env 6 σ)) (σ 1) (σ 1) s)
    (good : G.W (Rows.edge a (env 6 σ)) (σ 1)) :
    ¬ ∃ z, sat (ext z (ext (σ 1) (env 6 σ))) a.copy := by
  intro old
  have h := (rawAtBoundary a (env 6 σ) (σ 1)).mp
    ((atUn 6 σ a.raw 1).mp raw)
  exact noSelfFromSingleton single good ((h (σ 1)).mpr ⟨old,upper⟩)

theorem upperFromHigh (a : Levels) (ρ : Fin 8 → M)
    (hi : sat ρ (Rows.high a)) (x : M) :
    sat (ext x ρ) a.upper ↔ G.W (Rows.edge a ρ) x := by
  simp only [Rows.high,sat,sat_iff,sat_ex,sat_and,atUn 1,atUn 2,atRel 2,
    pop 0,pop 1,Rows.fallingAt] at hi
  exact hi x

def singletonRows (a : Levels) : Form 8 :=
  .all (.ex (.all (.iff (rel 3 a.edge 0 1) (.eq (.var 0) (.var 2)))))

theorem singletonRowsAt (a : Levels) (ρ : Fin 8 → M)
    (single : sat ρ (singletonRows a)) (x : M) :
    ∃ s, G.Double (Rows.edge a ρ) x x s := by
  simp only [singletonRows,sat,sat_ex,sat_iff,atRel 3,pop 0,pop 1,pop 2] at single
  obtain ⟨s,h⟩ := single x
  exact ⟨s,fun v => (h v).trans ⟨fun p => .inl p,fun p => Or.elim p id id⟩⟩

/-- T02, T03, high and singleton rows at this very valuation force W
to be a genuinely new label. There is no old W to repair by choosing
another representative of its raw row. -/
theorem boundaryFreshAt (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (upper : sat σ (un 6 a.upper 1))
    (hi : sat (env 6 σ) (Rows.high a))
    (single : sat (env 6 σ) (singletonRows a)) :
    ¬ sat σ (un 6 (Rows.old a) 1) := by
  have u := (atUn 6 σ a.upper 1).mp upper
  have no := boundaryNotOldAt a σ raw u
    (singletonRowsAt a (env 6 σ) single (σ 1))
    ((upperFromHigh a (env 6 σ) hi (σ 1)).mp u)
  intro old
  have h := (atUn 6 σ (Rows.old a) 1).mp old
  simp only [Rows.old,sat_ex,atRel 2,pop 0,pop 1] at h
  exact no h

#print axioms noSelfFromSingleton
#print axioms boundaryNotOldAt
#print axioms upperFromHigh
#print axioms singletonRowsAt
#print axioms boundaryFreshAt
end LTF.TOP1
