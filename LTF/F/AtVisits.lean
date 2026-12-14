import LTF.F.LiveAssembly

/-! A cover works at every visit, even if its trial, auxiliary list and
numeric list vary with the requested length. The point is to apply the
bound j < i *after* choosing i. The condition code need not be bounded. -/
namespace LTF.F.Live
open Laver.Arith LTF.A.Model LTF.F.Internal LTF.F.Joint LTF.F.Joint.Decode

variable {M : Type} [Ops M] [IsPA M]

def Bundle (test : Form 8) (ρ : Fin 3 → M) (i : M) : Prop :=
  ∃ r u z, sat (ext r (ext i ρ)) failed ∧
    ∀ j, lt j i → sat (ext j (ext z (ext u (ext r (ext i ρ))))) (groups test)

theorem coverAt (item : Form 5) (test : Form 8) (ρ : Fin 3 → M) (i : M) :
    sat (ext i ρ) (.ex (groupPlan item test).schedule.batch.cover) ↔
      Bundle test ρ i := by
  change sat (ext i ρ) (.ex (.and failed (Valuation.allNames (groups test)))) ↔ _
  simp only [Bundle, Valuation.allNames, Valuation.passes, sat_ex, sat_and, sat, val]
  constructor
  · rintro ⟨r,h,u,z,q⟩
    exact ⟨r,u,z,h,q⟩
  · rintro ⟨r,u,z,h,q⟩
    exact ⟨r,h,u,z,q⟩

theorem allVisits (test : Form 8) (ρ : Fin 3 → M) (ctx : SatCtx ρ I.Schedule.bad)
    (allI : ∀ i, Bundle test ρ i) (l j : M) :
    sat (ext l (ext j ρ)) (offer test) := by
  obtain ⟨c,hc⟩ := recordedAt test ρ ctx (pair l j)
  apply (offer_iff test ρ l j).mpr
  refine ⟨c,hc,(visit_iff test ρ l j c).mpr ?_⟩
  intro i
  obtain ⟨r,u,z,h,q⟩ := allI i
  exact ⟨r,u,z,h,fun _ x _ hx => q x hx⟩

theorem noMiss (test : Form 8)
    (bundles : ∀ (N : Type) [Ops N] [IsPA N] (ρ : Fin 3 → N),
      SatCtx ρ I.Schedule.bad → ∀ i, Bundle test ρ i) :
    Proof I.Schedule.bad (Stages.missed (offer test) (run test) (groups test)) := by
  apply completeCtx
  intro N o a ρ ctx
  rw [Stages.missed,sat]
  intro i
  rw [sat]
  intro j
  rw [sat]
  intro _
  rw [sat,sat,sat_ex]
  intro none
  exact (none ⟨num 0,(search_iff test ρ i j _).mpr
    (allVisits test ρ ctx (@bundles N o a ρ ctx) (num 0) j)⟩).elim

/-- The candidate argument of the receiving plan is independent
of the round search. No change to the group test is allowed. -/
theorem missed_iff (item : Form 5) (test : Form 8) :
    Proof I.Schedule.bad (Stages.missed (offer test) (run test) (groups test)) ↔
      Proof I.Schedule.bad (.all (.ex (groupPlan item test).schedule.batch.cover)) := by
  constructor
  · intro h
    exact simultaneous item (groups test) (run test) (live test)
      (Stages.every Joint.order (offer test) (run test) (groups test) (selected test) h)
  · intro h
    apply noMiss
    intro N o a ρ ctx i
    have allI := soundCtx h ρ ctx
    rw [sat] at allI
    exact (coverAt item test ρ i).mp (allI i)

#check missed_iff
#print axioms allVisits
#print axioms noMiss
#print axioms missed_iff
end LTF.F.Live
