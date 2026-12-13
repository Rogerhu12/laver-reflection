import LTF.LA2.Assignment

/-! The equality equation forces the two zero names to be similar. -/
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

theorem atZero (σ : Fin 13 → M) (W : World)
    (i : M) (he : Gets (σ 0) i (num 0)) (hc : σ 1 = diag i)
    (hitRoot : mark (σ 2) (σ 1) (σ 0))
    (rule : sat σ (atomic W (slot 10) (slot 11) (slot 12) 13)) :
    sat (ext (num 0) (ext (num 0) (ext i (ext i σ)))) (W.same (slot 15) (slot 16) 17) := by
  let o : M := num 0
  let η := ext o (ext o (ext i (ext i σ)))
  have v : sat η (value (slot 12) (slot 14) (slot 16) 17) := seesZero he rfl
  have w : sat η (value (slot 12) (slot 13) (slot 15) 17) := seesZero he rfl
  have pairOfTests := rule i i o o w v
  have eqTest := ((sat_and ..).mp pairOfTests).1
  exact ((sat_iff ..).mp (eqTest hc)).mp
    ((signAt η (slot 10 17) (slot 11 17) (slot 12 17)).mpr hitRoot)

theorem atomicZero (σ : Fin 13 → M) (f : Frame)
    (i : M) (he : Gets (σ 0) i (num 0)) (hc : σ 1 = diag i)
    (hitRoot : mark (σ 2) (σ 1) (σ 0))
    (rule : sat σ (atomic (quotient f interior) (slot 10) (slot 11) (slot 12) 13)) :
    False := by
  let η := ext (num 0) (ext (num 0) (ext i (ext i σ)))
  have same := atZero σ (quotient f interior) i he hc hitRoot rule
  change sat η (binary f (Raw.sim interior) (slot 15) (slot 16) 17) at same
  rw [binaryAt] at same
  exact noSelf _ same

#print axioms atomicZero
end LTF.LA2
