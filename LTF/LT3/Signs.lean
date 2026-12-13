import LTF.LT3.Collapse
import LTF.LT3.Mask

/-! The same obstruction at the real sparse sign predicates. Only
the negative direction of the universal rule is required. The change
of valuation at a witness retains both of the original masks. -/
namespace LTF.LT3.Mask
open Laver.Arith LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (slot no both arr iffF eqn someF eitherF)
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 4096
variable {M : Type} [Ops M]

def world := quotient ambient Endpoint.edge

def frame (ρ : Fin 11 → M) (b p s c e : M) : Fin 16 → M :=
  ext e (ext c (ext s (ext p (ext b ρ))))

def Local (ρ : Fin 11 → M) (b p s : M) : Prop :=
  ∀ c e, mark p c e →
    sat (frame ρ b p s c e) (atomic world (slot 13) (slot 14) (slot 15) 16) ∧
    sat (frame ρ b p s c e) (propositional (slot 12) (slot 13) (slot 14) (slot 15) 16) ∧
    sat (frame ρ b p s c e) (binder world (slot 11) (slot 12) (slot 13) (slot 14) (slot 15) 16)

private def Pick (e i x : M) := ¬Gets e i x → (¬∃ v, Gets e i v) ∧ x = num 1

private theorem pick (e i : M) : ∃ x, Pick e i x := by
  by_cases h : ∃ v, Gets e i v
  · obtain ⟨x,g⟩ := h
    exact ⟨x,fun bad => (bad g).elim⟩
  · exact ⟨num 1,fun _ => ⟨h,rfl⟩⟩

variable [IsPA M]

private theorem impossible {n : Nat} (σ : Fin n → M) (x y : LaverReflection.T)
    (h : sat σ (Endpoint.Signs.binary ambient (Endpoint.Raw.sim Endpoint.edge) x y n)) :
    False := by
  rw [Endpoint.Signs.binary, sat_sub] at h
  let ρ : Fin 8 → M := fun i => val σ (ambient i n)
  apply noSim ρ (val σ (x n)) (val σ (y n))
  let f : Laver.Arith.Sub 10 n := Fin.cases (x n) (Fin.cases (y n) (fun i => ambient i n))
  have eq : (fun i => val σ (f i)) = ext (val σ (x n)) (ext (val σ (y n)) ρ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [← eq]
  exact h

variable {ρ : Fin 11 → M} {b p s : M}

private theorem rejectAtom (L : Local ρ b p s) (i j e : M)
    (hp : mark p (two 1 i j) e) (hs : mark s (two 1 i j) e) : False := by
  let η := frame ρ b p s (two 1 i j) e
  obtain ⟨x,hx⟩ := pick e i
  obtain ⟨y,hy⟩ := pick e j
  let σ := ext y (ext x (ext j (ext i η)))
  have vx : sat σ (value (slot 15) (slot 16) (slot 18) 20) := by
    simp only [value, eitherF, arr, no, someF, both, eqn, Endpoint.Signs.get,
      sat, sat_and, sat_ex, sat_read]
    exact hx
  have vy : sat σ (value (slot 15) (slot 17) (slot 19) 20) := by
    simp only [value, eitherF, arr, no, someF, both, eqn, Endpoint.Signs.get,
      sat, sat_and, sat_ex, sat_read]
    exact hy
  have clause := ((sat_and ..).mp ((L _ _ hp).1 i j x y vx vy)).2
  have sign : sat σ (hit (slot 13) (slot 14) (slot 15) 20) := by
    rw [hit,signAt]
    exact hs
  have h := ((sat_iff ..).mp (clause rfl)).mp sign
  obtain ⟨v,hv⟩ := (sat_ex ..).mp h
  exact impossible (ext v σ) (slot 20) (slot 18)
    ((sat_and ..).mp ((sat_and ..).mp hv).2).2

theorem localRules (L : Local ρ b p s) : Rules p s where
  mem := rejectAtom L
  neg := by
    intro x e hp
    have h := ((sat_and ..).mp ((L _ _ hp).2.1 x)).1 rfl
    simp only [both, iffF, no, hit, sat_and, sat_iff, sat, signAt] at h
    exact h
  imp := by
    intro x y e hp
    have h := ((sat_and ..).mp ((L _ _ hp).2.1 x)).2 y rfl
    simp only [both, iffF, arr, hit, sat_and, sat_iff, sat, signAt] at h
    exact h
  allNeg := by
    intro i y e hp hs
    have neg := ((sat_and ..).mp ((L _ _ hp).2.2 i y rfl)).2
    have h : sat (ext y (ext i (frame ρ b p s (two 4 i y) e)))
        (no (hit (slot 13) (slot 14) (slot 15)) 18) := by
      simp only [no, hit, sat, signAt]
      exact hs
    obtain ⟨x,hx⟩ := (sat_ex ..).mp (neg h)
    obtain ⟨v,hv⟩ := (sat_ex ..).mp ((sat_and ..).mp hx).2
    have out := ((sat_and ..).mp hv).2
    simp only [both, no, hit, sat, sat_and, signAt] at out
    exact ⟨v,out⟩

theorem noPositive (σ : Fin 11 → M) (d : M)
    (eq : σ 1 = packed d) (h : sat σ (positive world (slot 9) (slot 10) 11)) : False := by
  obtain ⟨p,hp⟩ := (sat_ex ..).mp (h (num 0))
  obtain ⟨s,hs⟩ := (sat_ex ..).mp hp
  obtain ⟨u,q⟩ := (sat_and ..).mp hs
  obtain ⟨v,a⟩ := (sat_and ..).mp q
  have L : Local σ (num 0) p s := by
    intro c e hc
    have active : sat (frame σ (num 0) p s c e) (hit (slot 12) (slot 14) (slot 15) 16) := by
      simp only [hit, signAt]
      exact hc
    obtain ⟨aa,z⟩ := (sat_and ..).mp (a c e active)
    exact ⟨aa,(sat_and ..).mp z⟩
  apply (localRules L).noPacked d
  rw [← eq]
  exact ⟨σ 0,(signAt ..).mp u,(signAt ..).mp v⟩

theorem noHolds (σ : Fin 10 → M) (d : M) (eq : σ 0 = packed d)
    (h : sat σ (holds world (slot 9) 10)) : False := by
  apply noPositive (ext (num 0) σ) d eq
  apply h (num 0)
  intro j x _
  change sat _ (Endpoint.Signs.unary ambient (Endpoint.Raw.well Endpoint.edge) (slot 12) 13)
  rw [Endpoint.Signs.unary,sat_sub]
  let τ := ext x (ext j (ext (num 0) σ))
  let τ₀ := fun i : Fin 8 => val τ (ambient i 13)
  have e : (fun i => val τ (Fin.cases (slot 12 13) (fun u => ambient u 13) i)) =
      ext x τ₀ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [e]
  exact upper _ _

end LTF.LT3.Mask
