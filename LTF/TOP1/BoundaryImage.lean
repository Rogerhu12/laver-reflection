import LTF.TOP1.BoundaryQuotient

/-! T1-R: turn the T03 row equation into an exact statement about
the whole quotient world, not merely its six chosen labels. With
the original inclusion test, the quantifier is precisely over
eligible lower labels. The boundary class cannot be in that image. -/
namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.I (Levels)
open LTF.L1.Rows (un rel env atUn atRel pop)
variable {M : Type} [Ops M]

theorem preservesAt (a : Levels) (ρ : Fin 8 → M) :
    sat ρ a.preserves ↔
      ∀ z x, sat (ext z (ext x ρ)) a.copy →
        (sat (ext z ρ) a.lower ↔ sat (ext x ρ) a.upper) := by
  change sat ρ (.all (.all (.imp (rel 2 a.copy 1 0)
    (.iff (un 2 a.lower 1) (un 2 a.upper 0))))) ↔ _
  simp only [sat,sat_iff,atRel 2,atUn 2,pop 0,pop 1]
  <;> rfl

theorem boundaryImage (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (L : G.Level (Rows.edge a (env 6 σ)))
    (upper : ∀ x, sat (ext x (env 6 σ)) a.upper ↔
      G.W (Rows.edge a (env 6 σ)) x)
    (hw : G.W (Rows.edge a (env 6 σ)) (σ 1)) (X : L.World) :
    L.mem X (L.cls (σ 1) hw) ↔
      ∃ z x, ∃ hx : G.W (Rows.edge a (env 6 σ)) x,
        sat (ext z (ext x (env 6 σ))) a.copy ∧ L.cls x hx = X := by
  have h := (rawAtBoundary a (env 6 σ) (σ 1)).mp
    ((atUn 6 σ a.raw 1).mp raw)
  rw [L.mem_cls]
  constructor
  · rintro ⟨x,hx,e,k⟩
    obtain ⟨⟨z,c⟩,_⟩ := (h x).mp e
    exact ⟨z,x,hx,c,k⟩
  · rintro ⟨z,x,hx,c,k⟩
    exact ⟨x,hx,(h x).mpr ⟨⟨z,c⟩,(upper x).mpr hx⟩,k⟩

/-- The exact image of the original eligible lower points, by the
same copy relation and the same W from T03. -/
theorem boundaryLowerImage (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (inc : sat (env 6 σ) a.preserves)
    (L : G.Level (Rows.edge a (env 6 σ)))
    (hi : sat (env 6 σ) (Rows.high a))
    (hw : G.W (Rows.edge a (env 6 σ)) (σ 1)) (X : L.World) :
    L.mem X (L.cls (σ 1) hw) ↔
      ∃ z x, ∃ hx : G.W (Rows.edge a (env 6 σ)) x,
        sat (ext z (env 6 σ)) a.lower ∧
        sat (ext z (ext x (env 6 σ))) a.copy ∧ L.cls x hx = X := by
  have U := upperFromHigh a (env 6 σ) hi
  have I := (preservesAt a (env 6 σ)).mp inc
  rw [boundaryImage a σ raw L U hw X]
  constructor
  · rintro ⟨z,x,hx,c,k⟩
    exact ⟨z,x,hx,(I z x c).mpr ((U x).mpr hx),c,k⟩
  · rintro ⟨z,x,hx,_,c,k⟩
    exact ⟨z,x,hx,c,k⟩

theorem boundaryImageProper (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (inc : sat (env 6 σ) a.preserves)
    (L : G.Level (Rows.edge a (env 6 σ)))
    (hi : sat (env 6 σ) (Rows.high a))
    (hw : G.W (Rows.edge a (env 6 σ)) (σ 1))
    (cut : G.Slice (Rows.edge a (env 6 σ))
      (fun x => G.Sim (Rows.edge a (env 6 σ)) x (σ 1))) :
    ¬ ∃ z x, ∃ hx : G.W (Rows.edge a (env 6 σ)) x,
      sat (ext z (env 6 σ)) a.lower ∧
      sat (ext z (ext x (env 6 σ))) a.copy ∧
      L.cls x hx = L.cls (σ 1) hw := by
  intro h
  have e := (boundaryLowerImage a σ raw inc L hi hw _).mpr h
  obtain ⟨x,hx,p,k⟩ := L.mem_cls.mp e
  exact noSimSelf L cut hw p (L.eq_cls.mp k)

#print axioms preservesAt
#print axioms boundaryImage
#print axioms boundaryLowerImage
#print axioms boundaryImageProper
end LTF.TOP1
