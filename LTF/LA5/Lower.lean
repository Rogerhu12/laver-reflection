import LTF.LA5.Record

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M]

variable [IsPA M]

/-- Change just the candidate member. The orbit and the bound on the
row label are insensitive to this slot. -/
theorem lowerRoot (ρ : Fin 8 → M) (x y : M) (i : Nat) (hi : i = 9 ∨ i = 8)
    (h : sat (ext x (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10)) :
    sat (ext rootName (ext y ρ)) (Signs.below (slot 4) (slot 6) (slot i) 10) := by
  simp only [Signs.below,someF,both,sat_ex,sat_and,Signs.get,sat_read] at h ⊢
  obtain ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,path,cell⟩ := h
  let env := fun b : M => ext v (ext u (ext l (ext p (ext t (ext s (ext b (ext y ρ)))))))
  have move (f : Form 16)
      (hf : f = f.sub (fun j => if j.val = 6 then .num 0 else .var j)) :
      sat (env x) f → sat (env rootName) f := by
    rw [hf,sat_sub,sat_sub]
    have e : (fun j : Fin 16 => val (env x) (if j.val = 6 then .num 0 else .var j)) =
        (fun j : Fin 16 => val (env rootName) (if j.val = 6 then .num 0 else .var j)) := by
      funext j
      match j with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
      | ⟨i+7,_⟩ => split <;> rfl
    rw [e]
    exact id
  refine ⟨s,t,p,l,u,v,gs,gt,gp,gl,gu,?_,?_⟩
  · exact move (orbit (.var 5) (.var 4) (.var 3) (.var 9) (.var 1) (.var 0)) rfl path
  · rcases hi with rfl|rfl
    · exact number_below (env rootName) (.var 6) (.var 0) (num 0) rfl
    · change sat (env x) (cellBelow (.var 7) (.var 0)) at cell
      change sat (env rootName) (cellBelow (.var 7) (.var 0))
      simp only [cellBelow,sat_ex,sat_and,sat,sat_read,val_lift] at cell ⊢
      exact cell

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
