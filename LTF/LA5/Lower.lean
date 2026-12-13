import LTF.LA5.Visit
import LTF.LA5.Record

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

open LTF.F.Joint.Decode (coordinate emptyEq)

private def trajectory (s t p j x y : M) : Prop :=
  sat (ext s (ext t (ext p (ext j (ext x (ext y Fin.elim0))))))
    (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))

omit [IsPA M] in
private theorem pathAt (ρ : Fin n → M) (s t p j x y : Term n) :
    sat ρ (orbit s t p j x y) ↔
      trajectory (val ρ s) (val ρ t) (val ρ p) (val ρ j) (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 6 n :=
    Fin.cases s (Fin.cases t (Fin.cases p (Fin.cases j (Fin.cases x (Fin.cases y Fin.elim0)))))
  have h := sat_sub ρ σ (orbit (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  rw [Erase.path] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ s) (ext (val ρ t) (ext (val ρ p)
      (ext (val ρ j) (ext (val ρ x) (ext (val ρ y) Fin.elim0))))) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

private def under (x y : M) :=
  sat (ext x (ext y Fin.elim0)) (cellBelow (.var 0) (.var 1))

omit [IsPA M] in
private theorem cellAt (ρ : Fin n → M) (x y : Term n) :
    sat ρ (cellBelow x y) ↔ under (val ρ x) (val ρ y) := by
  let σ : Laver.Arith.Sub 2 n := Fin.cases x (Fin.cases y Fin.elim0)
  have h := sat_sub ρ σ (cellBelow (.var 0) (.var 1))
  rw [Erase.cell] at h
  have eq : (fun i => val ρ (σ i)) = ext (val ρ x) (ext (val ρ y) Fin.elim0) := by
    repeat' first | apply coordinate | rfl | exact emptyEq
  rw [eq] at h
  exact h

/-- Change just the candidate member. The orbit and the bound on the
row label are insensitive to this slot. -/
theorem lowerRoot (ρ : Fin 8 → M) (x y : M) (i : Nat) (hi : i = 9 ∨ i = 8)
    (h : sat (ext x (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10)) :
    sat (ext rootName (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10) := by
  simp only [Signs.below,someF,both,sat_ex,sat_and,Signs.get,sat_read,pathAt,cellAt] at h ⊢
  obtain ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,cell⟩ := h
  refine ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,?_⟩
  rcases hi with rfl|rfl
  · exact number_below (ext rootName (ext v Fin.elim0)) (.var 0) (.var 1) (num 0) rfl
  · exact cell

omit [IsPA M] in
theorem edgeAt (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) (Signs.binary Signs.ambient edge (slot 9) (slot 8) 10) ↔
    sat (ext x (ext y ρ)) edge := by
  rw [Signs.binary,sat_sub]
  apply Iff.of_eq
  apply congrArg (fun τ => sat τ edge)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩
  | ⟨8,_⟩ | ⟨9,_⟩ => rfl
  | ⟨j+10,h⟩ => omega

end LTF.LA5
