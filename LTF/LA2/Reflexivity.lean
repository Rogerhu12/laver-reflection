import LTF.LA2.Root
import LTF.LA2.Atomic

namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

omit [IsPA M] in
/-- Expose the valuation quantifier without reducing the graph of the
specific interior. All conversions here are uniform in the world. -/
private theorem useHolds (σ : Fin 7 → M) (w : World)
    (h : sat σ (holds w (slot 6) 7)) (u : M)
    (a : sat (ext u σ) (assignment w (slot 7) 8)) :
    sat (ext u σ) (positive w (slot 6) (slot 7) 8) := by
  simp only [holds,LaverReflection.each,LaverReflection.arr,sat] at h
  exact h u a

private theorem blockRoot (σ : Fin 7 → M) (w : World) (i : M)
    (hc : σ 0 = diag i)
    (admitZero : ∀ u, Zeros u → sat (ext u σ) (assignment w (slot 7) 8))
    (reject : ∀ ρ : Fin 13 → M, Gets (ρ 0) i (num 0) → ρ 1 = diag i →
      mark (ρ 2) (ρ 1) (ρ 0) →
      sat ρ (atomic w (slot 10) (slot 11) (slot 12) 13) → False) :
    ¬ sat σ (holds w (slot 6) 7) := by
  intro h
  obtain ⟨u,hi,hu⟩ := zeroList i
  obtain ⟨ρ,he,eq,hit,rule⟩ := rootRule σ w u (useHolds σ w h u (admitZero u hu))
  exact reject ρ (he.symm ▸ hi) (eq.trans hc) hit rule

private theorem blocked (σ : Fin 7 → M) (f : Frame) (i : M) (hc : σ 0 = diag i) :
    ¬ sat σ (holds (quotient f interior) (slot 6) 7) :=
  blockRoot σ (quotient f interior) i hc (fun _ a => admissible σ f a)
    (fun ρ => atomicZero ρ f i)

theorem refute (σ : Fin 7 → M) {i : M} (hc : σ 0 = diag i) :
    ¬ sat σ Signs.truth :=
  blocked σ (frameAt (slot 4) (slot 3) (N 0) (N 0)) i hc

theorem codeEq : (num (B.Fm.eq 0 0).code : M) = diag (num 0) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

#print axioms refute
end LTF.LA2
