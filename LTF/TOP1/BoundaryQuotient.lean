import LTF.TOP1.BoundaryFresh

/-! T1-R: strengthen literal boundary freshness to freshness of the
whole equivalence class. Only a slice of the actual transitive cover
by the boundary's bisimulation class is required. We keep that slice
explicit, since the five raw row laws alone do not produce it. -/
namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.I (Levels)
open LTF.L1.Rows (un rel env atUn atRel pop)
variable {M : Type} [Ops M]

theorem noSimSelf {α : Type} {E : α → α → Prop}
    (L : G.Level E) {w x : α}
    (cut : G.Slice E (fun v => G.Sim E v w))
    (good : G.W E w) (edge : E x w) (same : G.Sim E x w) : False := by
  obtain ⟨t,wt,closed⟩ := L.toRows.cover w
  obtain ⟨s,hs⟩ := cut t
  apply good
  refine ⟨s,(hs w).mpr ⟨wt,L.refl w⟩,?_⟩
  intro v hv
  obtain ⟨vt,vw⟩ := (hs v).mp hv
  obtain ⟨u,uv,ux⟩ := vw.matching.2 x edge
  exact ⟨u,(hs u).mpr ⟨closed v vt u uv,L.trans ux same⟩,uv⟩

theorem boundaryClassFreshAt (a : Levels) (σ : Fin 14 → M)
    (raw : sat σ (un 6 a.raw 1))
    (L : G.Level (Rows.edge a (env 6 σ)))
    (sim : ∀ x y, sat (ext x (ext y (env 6 σ))) a.sim ↔
      G.Sim (Rows.edge a (env 6 σ)) x y)
    (cut : G.Slice (Rows.edge a (env 6 σ))
      (fun v => G.Sim (Rows.edge a (env 6 σ)) v (σ 1)))
    (good : G.W (Rows.edge a (env 6 σ)) (σ 1)) :
    ¬ sat σ (copyClass a 1) := by
  intro old
  have member := (boundaryClassAt a σ 1 raw).mpr old
  obtain ⟨x,e,_,same⟩ := (memberAtBoundary a σ 1 1).mp member
  exact noSimSelf L cut good e ((sim x (σ 1)).mp same)

def liftSix (p : Form 8) : Form 14 := p.lift.lift.lift.lift.lift.lift

theorem liftSixAt (σ : Fin 14 → M) (p : Form 8) :
    sat σ (liftSix p) ↔ sat (env 6 σ) p := by
  have e : σ = ext (σ 0) (ext (σ 1) (ext (σ 2) (ext (σ 3)
      (ext (σ 4) (ext (σ 5) (env 6 σ)))))) := by
    funext i
    refine Fin.cases ?_ (fun a => ?_) i
    · rfl
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    refine Fin.cases ?_ (fun c => ?_) b
    · rfl
    refine Fin.cases ?_ (fun d => ?_) c
    · rfl
    refine Fin.cases ?_ (fun e => ?_) d
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) e <;> rfl
  conv => lhs; rw [e]
  rw [liftSix,sat_lift,sat_lift,sat_lift,sat_lift,sat_lift,sat_lift]

/-- Exact PA sequent: the four paid inputs force literal freshness of
the boundary. The class-level version above uses a separate slice. -/
theorem boundaryFresh (a : Levels) {Γ : Context 14}
    (raw : Proof Γ (un 6 a.raw 1))
    (upper : Proof Γ (un 6 a.upper 1))
    (hi : Proof Γ (liftSix (Rows.high a)))
    (single : Proof Γ (liftSix (singletonRows a))) :
    Proof Γ (.neg (un 6 (Rows.old a) 1)) := by
  apply I.consequence
  intro N _ _ σ ctx
  exact boundaryFreshAt a σ (soundCtx raw σ ctx) (soundCtx upper σ ctx)
    ((liftSixAt σ _).mp (soundCtx hi σ ctx))
    ((liftSixAt σ _).mp (soundCtx single σ ctx))

#print axioms noSimSelf
#print axioms boundaryClassFreshAt
#print axioms liftSixAt
#print axioms boundaryFresh
end LTF.TOP1
