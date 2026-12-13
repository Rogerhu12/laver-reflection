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

def Local (w : World) (ρ : Fin 11 → M) (b p s : M) : Prop :=
  ∀ c e, mark p c e →
    sat (frame ρ b p s c e) (atomic w (slot 13) (slot 14) (slot 15) 16) ∧
    sat (frame ρ b p s c e) (propositional (slot 12) (slot 13) (slot 14) (slot 15) 16) ∧
    sat (frame ρ b p s c e) (binder w (slot 11) (slot 12) (slot 13) (slot 14) (slot 15) 16)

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

def NoMember (M : Type) [Ops M] (w : World) :=
  ∀ σ : Fin 20 → M, ¬ sat σ (w.mem (slot 18) (slot 19) 20)

theorem noneHere : NoMember M world := by
  intro σ h
  obtain ⟨v,hv⟩ := (sat_ex ..).mp h
  exact impossible (ext v σ) (slot 20) (slot 18)
    ((sat_and ..).mp ((sat_and ..).mp hv).2).2

variable {w : World} {ρ : Fin 11 → M} {b p s : M}

theorem rejectAtom (none : NoMember M w) (L : Local w ρ b p s) (i j e : M)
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
  exact none σ (((sat_iff ..).mp (clause rfl)).mp sign)

end LTF.LT3.Mask
