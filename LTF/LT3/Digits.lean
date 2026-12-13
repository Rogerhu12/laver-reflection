import LTF.LT3.Zero
import LTF.L1.Top

/-! Read the actual PA list supplied by T04. Every read below m
uses the same code as both of the endpoint reads. -/
namespace LTF.LT3
open Laver.Arith LTF.A.Model LTF.L1
open LTF.Endpoint (a)
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 4096

/-- The inner slots are h,a₀,z,f,D,e,W,V,r,l,K,m,… . -/
def trace : Form 18 :=
  .ex (.and (I.Trial.read (.var 0) (.num 0) (.var 2))
    (.and (I.Trial.read (.var 0) (.var 11) (.var 10))
      (.all (.imp (.lt (.var 0) (.var 12)) (.ex (.ex
        (.and (I.Trial.read (.var 3) (.var 2) (.var 1))
          (I.Trial.read (.var 3) (Laver.Arith.next (.var 2)) (.var 0)))))))))

def omegaCtx (Δ : Context 14) : Context 18 := trace :: Top.raised Δ 4

/-- Keep the T04 digit code u when binding z. The guard on the
index is internal to PA. This projection works for arbitrary D,f,a₀. -/
theorem traceAt (b : I.Levels) {M : Type} [Ops M] [IsPA M] (ρ : Fin 14 → M)
    (h : sat ρ (Top.name b)) (d f x : M) :
    ∃ z, sat (ext x (ext z (ext f (ext d ρ)))) trace := by
  rw [Top.name,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  rw [sat_and,sat_read,sat_and] at hu
  have first : sat (ext u ρ) (Top.first b) := hu.2.1
  rw [Top.first,sat_ex] at first
  obtain ⟨z,hz⟩ := first
  rw [sat_and,sat_read] at hz
  refine ⟨z,?_⟩
  rw [trace,sat_ex]
  refine ⟨u,?_⟩
  rw [sat_and,sat_read,sat_and,sat_read]
  refine ⟨hz.1,hu.1,?_⟩
  intro j hj
  have chain : sat (ext u ρ) (Top.chain b) := hu.2.2
  have hj' := chain j hj
  rw [sat_ex] at hj'
  obtain ⟨v,hv⟩ := hj'
  obtain ⟨w,hw⟩ := (sat_ex ..).mp hv
  rw [sat_and,sat_read,sat_and,sat_read] at hw
  simp only [sat_ex,sat_and,sat_read]
  exact ⟨v,w,hw.1,hw.2.1⟩

variable {Δ : Context 14}

theorem t20 (history : Proof Δ (Top.name a)) : Proof Δ (hide 14 4 trace) := by
  apply I.consequence
  intro M _ _ ρ ctx
  obtain ⟨z,hz⟩ := traceAt a ρ (soundCtx history ρ ctx)
    (pair (num 0) (S (ρ 6))) (ρ 0) bottom
  simp only [hide,sat_ex]
  exact ⟨pair (num 0) (S (ρ 6)),ρ 0,z,bottom,hz⟩

theorem zeroLength : Proof [trace] (.imp (.eq (.var 10) (.num 0)) (.eq (.var 1) (.var 9))) := by
  apply I.consequence
  intro M _ _ σ ctx hz
  have h : sat σ trace := ctx _ (.head _)
  rw [trace,sat_ex] at h
  obtain ⟨u,hu⟩ := h
  rw [sat_and,sat_read,sat_and,sat_read] at hu
  have first : Gets u (num 0) (σ 1) := hu.1
  have last : Gets u (σ 10) (σ 9) := hu.2.1
  change σ 10 = num 0 at hz
  rw [hz] at last
  exact gets_unique first last

end LTF.LT3
