import LTF.TOP3.PayPayload
import LTF.TOP3.GameRecursion
import LTF.TOP3.OneTrial

/-! T3-R. Exact characterization of the original bounded host. A
single trial at count is all that is required. Its negative truth
conclusion follows from an opening strategy on the same instance. -/
namespace LTF.TOP3.Signs
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem arithmetic : Kernels M := by
  constructor
  · intro a k
    obtain ⟨B,h⟩ := additionBudget a k
    exact ⟨B,fun b hb θ => h b (le_of_lt hb) (m := 3) θ 0 1 2⟩
  · intro a k
    obtain ⟨B,h⟩ := multiplicationBudget a k
    exact ⟨B,fun b hb θ => h b (le_of_lt hb) (m := 3) θ 0 1 2⟩
  · intro a k
    obtain ⟨B,h⟩ := exponentiationBudget a k
    exact ⟨B,fun b hb θ => h b (le_of_lt hb) (m := 3) θ 0 1 2⟩

#print axioms arithmetic
end LTF.TOP3.Signs

namespace LTF.TOP3.High
open Laver.Arith LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]

theorem Host.noTruth (τ : Fin 3 → M) (h : Host τ) : ¬ sat τ I.datum.truth := by
  intro yes
  exact Host.noStart τ h (ordinaryStart Signs.arithmetic τ ((sat_and ..).mp h.1).1 yes)

theorem Host.test (τ : Fin 3 → M) (h : Host τ) : Test τ := by
  obtain ⟨u,f⟩ := Host.failedAtCount τ h
  exact ⟨u,((sat_and ..).mp f).1⟩

theorem exactHost (τ : Fin 3 → M) :
    Host τ ↔ sat τ I.datum.accepted ∧ Test τ ∧ ¬ sat τ I.datum.truth :=
  ⟨fun h => ⟨h.1,Host.test τ h,Host.noTruth τ h⟩,
    fun ⟨a,t,n⟩ => hostOfTest τ a t n⟩

theorem noTruthPA : Proof (Time.localCtx r.plan) (.neg I.datum.truth.lift.lift.lift) := by
  apply I.consequence
  intro N _ _ ρ ctx
  let τ : Fin 3 → N := fun i => ρ i.succ.succ.succ
  have split : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) τ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  rw [split] at ctx ⊢
  rw [sat,sat_lift,sat_lift,sat_lift]
  exact Host.noTruth τ ((host_iff _).mpr ⟨_,_,_,ctx⟩)

#print axioms Host.noTruth
#print axioms exactHost
#print axioms noTruthPA
end LTF.TOP3.High
