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

private theorem updateAt (σ : Fin 17 → M) :
    sat σ (Signs.update (slot 12) (slot 13) (slot 15) (slot 16) 17) ↔
      Update (σ 4) (σ 3) (σ 1) (σ 0) := by
  rw [Signs.update,LaverReflection.both,sat_and]
  apply and_congr
  · exact valueAt σ (slot 16) (slot 13) (slot 15) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [LaverReflection.each,LaverReflection.arr,LaverReflection.no,
    LaverReflection.eqn,sat]
  apply forall_congr'
  intro j
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro y
  let η := ext y (ext j σ)
  exact imp_congr
    (valueAt η (slot 12) (slot 17) (slot 18) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (valueAt η (slot 16) (slot 17) (slot 18) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

omit [IsPA M] in
private theorem domAt (σ : Fin 16 → M) :
    sat σ (world.dom (slot 15) 16) ↔
      domain (fun i => σ (param 10 i)) (σ 0) := by
  change sat σ (Signs.unary frame (Raw.well Signs.interior) (slot 15) 16) ↔ _
  rw [atUnary]
  unfold domain
  apply Iff.of_eq
  apply congrArg (fun e => sat (ext (σ 0) e) (Raw.well Signs.interior))
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨j+8,h⟩ => omega

theorem binderAt (σ : Fin 13 → M) :
    sat σ (Signs.binder world (slot 8) (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Binders (domain (fun i => σ (param 7 i))) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.binder,LaverReflection.each,LaverReflection.both,LaverReflection.arr,
    LaverReflection.eqn,LaverReflection.no,LaverReflection.someF,LaverReflection.less,
    Signs.hit,sat_and,sat,sat_ex,signAt,Nat.reduceAdd,domAt,updateAt]
  <;> rfl

theorem assignedAt (ρ : Fin 6 → M) (c e : M) :
    sat (ext e (ext c ρ)) (Signs.assignment world (slot 7) 8) ↔ Assigned (domain ρ) e := by
  simp only [Signs.assignment,LaverReflection.each,LaverReflection.arr,sat,Assigned]
  refine forall_congr' fun j => forall_congr' fun x => ?_
  let σ := ext x (ext j (ext e (ext c ρ)))
  apply imp_congr (valueAt σ (slot 7) (slot 8) (slot 9)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  change sat σ (Signs.unary frame (Raw.well Signs.interior) (slot 9) 10) ↔ _
  rw [atUnary]
  unfold domain
  apply Iff.of_eq
  apply congrArg (fun η => sat (ext x η) (Raw.well Signs.interior))
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨j+8,h⟩ => omega

end LTF.LA34
