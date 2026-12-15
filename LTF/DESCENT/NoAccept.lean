import LTF.DESCENT.MatrixProof
import LTF.TOP3.PayPayload
import LTF.TOP3.GameRecursion

/-! An accepted witness for this very instance would open the
original block, independently of the translation branch. -/
namespace LTF.DESCENT
open Laver.Arith LTF.A.Model LTF.H6
open LTF.TOP3.High LTF.TOP3.Signs
open LTF.I.Translate.PrefixPA (Accept)
variable {M : Type} [Ops M] [IsPA M] {ρ : Fin 6 → M} {x q t m c : M}

def core (ρ : Fin 6 → M) : Fin 3 → M := fun i => ρ i.succ.succ.succ

theorem hostHere (h : SatCtx ρ (Time.localCtx r.plan)) : Host (core ρ) := by
  refine (host_iff _).mpr ⟨ρ 2,ρ 1,ρ 0,?_⟩
  have eq : ρ = ext (ρ 0) (ext (ρ 1) (ext (ρ 2) (core ρ))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
  exact eq ▸ h

theorem kernels : Kernels M := by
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

structure ClosedInput (ρ : Fin 6 → M) (x t m c : M) : Prop where
  source : ρ 5 = pair t m
  target : x = pair t c
  cert : Inst.Cert (ρ 4) (num 2) m t c
  instanceAt : Binders.InstanceAt (ext m (ext t (core ρ))) x

theorem Given.split (h : Given (tail ρ) x q) : ∃ t m c, ClosedInput ρ x t m c := by
  have data := h.1
  rw [sat_instanceGraph] at data
  obtain ⟨l,drop,scope,t,m,c,a,b,k⟩ := data
  refine ⟨t,m,c,a,b,k,?_⟩
  rw [Binders.InstanceAt,sat_instanceGraph]
  exact ⟨l,drop,scope,t,m,c,a,b,k⟩

theorem ClosedInput.noAccept (h : ClosedInput ρ x t m c) (host : Host (core ρ)) :
    ¬ Accept t c (num 0) := by
  intro hit
  obtain ⟨u,pr,pos⟩ := realize kernels (Inst.closed_result h.cert) hit
  exact Host.noStart (core ρ) host ⟨t,m,x,c,u,h.source,h.instanceAt,h.target,pr,pos⟩

end LTF.DESCENT
