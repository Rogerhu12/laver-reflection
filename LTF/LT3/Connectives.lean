import LTF.LT3.Atomic

namespace LTF.LT3.Mask
open Laver.Arith LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (slot no both arr iffF)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
variable {M : Type} [Ops M] [IsPA M]
variable {ρ : Fin 11 → M} {b p s : M}

theorem localRules {w : World} (none : NoMember M w) (L : Local w ρ b p s) : Rules p s where
  mem := rejectAtom none L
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

end LTF.LT3.Mask
