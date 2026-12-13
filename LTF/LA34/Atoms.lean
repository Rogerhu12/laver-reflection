import LTF.LA34.Values

namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.Endpoint.Signs (Frame)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

omit [IsPA M] in
private theorem noEq (empty : EmptySim M) (σ : Fin n → M) (x y : T) : ¬ sat σ (world.same x y n) := by
  change ¬ sat σ (Signs.binary frame (Raw.sim Signs.interior) x y n)
  rw [atBinary]
  exact empty _ _ _

omit [IsPA M] in
private theorem noMem (empty : EmptySim M) (σ : Fin n → M) (x y : T) : ¬ sat σ (world.mem x y n) := by
  intro h
  obtain ⟨z,hz⟩ := (sat_ex ..).mp h
  exact noEq empty (ext z σ) (slot n) x ((sat_and ..).mp ((sat_and ..).mp hz).2).2

theorem atomAt (empty : EmptySim M) (σ : Fin 13 → M) :
    sat σ (Signs.atomic world (slot 10) (slot 11) (slot 12) 13) ↔
      Atoms (σ 2) (σ 1) (σ 0) := by
  constructor
  · intro h i j
    obtain ⟨x,hx⟩ := value_total (σ 0) i
    obtain ⟨y,hy⟩ := value_total (σ 0) j
    let η := ext y (ext x (ext j (ext i σ)))
    have u := (valueAt η (slot 12) (slot 13) (slot 15) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hx
    have v := (valueAt η (slot 12) (slot 14) (slot 16) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr hy
    have t := (sat_and ..).mp (h i j x y u v)
    have visit := signAt η (slot 10 17) (slot 11 17) (slot 12 17)
    exact ⟨fun eq g => noEq empty η (slot 15) (slot 16) (((sat_iff ..).mp (t.1 eq)).mp (visit.mpr g)),
      fun eq g => noMem empty η (slot 15) (slot 16) (((sat_iff ..).mp (t.2 eq)).mp (visit.mpr g))⟩
  · intro h i j x y _ _
    let η := ext y (ext x (ext j (ext i σ)))
    have visit := signAt η (slot 10 17) (slot 11 17) (slot 12 17)
    apply (sat_and ..).mpr
    constructor
    · intro eq
      apply (sat_iff ..).mpr
      exact ⟨fun g => ((h i j).1 eq (visit.mp g)).elim,
        fun g => (noEq empty η (slot 15) (slot 16) g).elim⟩
    · intro eq
      apply (sat_iff ..).mpr
      exact ⟨fun g => ((h i j).2 eq (visit.mp g)).elim,
        fun g => (noMem empty η (slot 15) (slot 16) g).elim⟩

end LTF.LA34
