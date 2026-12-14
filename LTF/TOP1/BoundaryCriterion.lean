import LTF.TOP1.IdleRepresentation

/-! T1-R: use the exact unquotiented boundary equation of T03.
Membership in the chosen W is precisely the upper copy-class
predicate, with all representatives quantified, not a test on the
selected label alone. This also supplies a necessary liveness
condition for any common T01/T09 cut. -/
namespace LTF.TOP1
open Laver.Arith LTF.A.Model LTF.L1
open LTF.I (Levels)
open LTF.L1.Rows (un rel env atUn atRel pop)
open LTF.D.Internal.Supply (hide)
variable {M : Type} [Ops M]

theorem rawAtBoundary (a : Levels) (ρ : Fin 8 → M) (w : M) :
    sat (ext w ρ) a.raw ↔
      ∀ x, sat (ext x (ext w ρ)) a.edge ↔
        (∃ z, sat (ext z (ext x ρ)) a.copy) ∧ sat (ext x ρ) a.upper := by
  change sat (ext w ρ) (.all (.iff (rel 2 a.edge 0 1)
    (.and (.ex (rel 3 a.copy 0 1)) (un 2 a.upper 0)))) ↔ _
  simp only [sat,sat_iff,sat_and,sat_ex,atRel 2,atRel 3,atUn 2,pop 0,pop 1,pop 2]
  <;> rfl

theorem memberAtBoundary (a : Levels) (σ : Fin 14 → M) (i j : Fin 14) :
    sat σ (Top.member a 6 i j) ↔
      ∃ x, sat (ext x (ext (σ j) (env 6 σ))) a.edge ∧
        sat (ext x (env 6 σ)) a.upper ∧
        sat (ext x (ext (σ i) (env 6 σ))) a.sim := by
  simp only [Top.member,sat_ex,sat_and,atRel 7,atUn 7,pop 6]
  <;> rfl

def copyClass (a : Levels) (i : Fin 14) : Form 14 :=
  .ex (.and (.ex (rel 8 a.copy 0 1))
    (.and (un 7 a.upper 0) (rel 7 a.sim 0 i.succ)))

theorem copyClassAt (a : Levels) (σ : Fin 14 → M) (i : Fin 14) :
    sat σ (copyClass a i) ↔
      ∃ x, (∃ z, sat (ext z (ext x (env 6 σ))) a.copy) ∧
        sat (ext x (env 6 σ)) a.upper ∧
        sat (ext x (ext (σ i) (env 6 σ))) a.sim := by
  simp only [copyClass,sat_ex,sat_and,atRel 8,atRel 7,atUn 7,pop 7,pop 6]
  <;> rfl

theorem boundaryClassAt (a : Levels) (σ : Fin 14 → M) (i : Fin 14)
    (raw : sat σ (un 6 a.raw 1)) :
    sat σ (Top.member a 6 i 1) ↔ sat σ (copyClass a i) := by
  have h := (rawAtBoundary a (env 6 σ) (σ 1)).mp
    ((atUn 6 σ a.raw 1).mp raw)
  rw [memberAtBoundary,copyClassAt]
  constructor
  · rintro ⟨x,e,u,s⟩
    exact ⟨x,((h x).mp e).1,u,s⟩
  · rintro ⟨x,c,u,s⟩
    exact ⟨x,(h x).mpr ⟨c,u⟩,u,s⟩

/-- T03 transports all W-membership tests to the actual copy classes.
No raw row saturation under sim is assumed. -/
theorem boundaryCriterion (a : Levels) {Γ : Context 14}
    (raw : Proof Γ (un 6 a.raw 1)) (i : Fin 14) :
    Proof Γ (.iff (Top.member a 6 i 1) (copyClass a i)) := by
  apply I.consequence
  intro N _ _ σ ctx
  exact (sat_iff ..).mpr (boundaryClassAt a σ i (soundCtx raw σ ctx))

def live (a : Levels) : Form 8 := .ex (.ex (rel 2 a.edge 0 1))

theorem liveAt (a : Levels) (ρ : Fin 8 → M) :
    sat ρ (live a) ↔ ∃ y x, sat (ext x (ext y ρ)) a.edge := by
  simp only [live,sat_ex,atRel 2,pop 0,pop 1]
  <;> rfl

/-- In the original eight slots, T01 and T09 together require a live
edge, even if the chosen cut says nothing about the other ten fields.
The proof is in PA and does not assume standard indices. -/
theorem requiresLive (a : Levels) {Γ : Context 8} {P : Form 14}
    (choose : Proof Γ (hide 8 6 P))
    (order : Proof (P :: Top.raised Γ 6) (Top.ordered a)) :
    Proof Γ (live a) := by
  have h := Top.mapHidden 6 choose order
  apply I.consequence
  intro N _ _ ρ ctx
  have d := soundCtx h ρ ctx
  simp only [hide,sat_ex] at d
  obtain ⟨k,l,r,v,w,e,d⟩ := d
  let σ := ext e (ext w (ext v (ext r (ext l (ext k ρ)))))
  have ordered : sat σ (Top.member a 6 4 3) := d
  obtain ⟨x,hx,_,_⟩ := (memberAtBoundary a σ 4 3).mp ordered
  exact (liveAt a ρ).mpr ⟨r,x,hx⟩

#print axioms rawAtBoundary
#print axioms memberAtBoundary
#print axioms copyClassAt
#print axioms boundaryClassAt
#print axioms boundaryCriterion
#print axioms liveAt
#print axioms requiresLive
end LTF.TOP1
