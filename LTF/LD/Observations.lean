import LTF.LD.World

/-! Keep the challenge, both diagrams and every locally opened assignment
unchanged. Only the interpretation of the atomic tests and of the domain
can depend on the level. This argument does not descend through the
syntax of an internally quantified conclusion. -/
namespace LTF.LD
open Laver.Arith (Form Term)
open LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (T slot each someF arr no both eitherF eqn iffF less)
open LTF.G.UnitPA.Coded (sat_read)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {W : World} {n : Nat}

private theorem hitAt (ρ : Fin n → M) (p c e : T) :
    sat ρ (hit p c e n) ↔ A.Model.mark (val ρ (p n)) (val ρ (c n)) (val ρ (e n)) :=
  F.Joint.Decode.signAt ρ (p n) (c n) (e n)

theorem assigned (hw : WorldSpec W) (σ : Fin n → M) (e : T) :
    sat σ (assignment W e n) := by
  simp only [assignment,each,arr,sat]
  intro j x _
  exact hw.dom _ _

private def flat : World where
  dom := fun _ _ => .eq (.num 0) (.num 0)
  same := fun _ _ _ => .neg (.eq (.num 0) (.num 0))
  mem := fun _ _ _ => .neg (.eq (.num 0) (.num 0))

private theorem flatSpec : WorldSpec flat :=
  ⟨fun _ _ => rfl,fun _ _ _ h => h rfl,fun _ _ _ h => h rfl⟩

private theorem localEq (hw : WorldSpec W) (σ : Fin n → M) (c e : T) :
    sat σ (positive W c e n) ↔ sat σ (positive flat c e n) := by
  simp only [positive,atomic,binder,each,someF,arr,no,both,iffF,
    sat_ex,sat_and,sat_iff,sat,hw.dom,hw.same,hw.mem,
    flatSpec.dom,flatSpec.same,flatSpec.mem]

/-- Semantic abbreviation for the very same positive diagram with
the two free inputs c and w. Neither has to be a standard number. -/
def observed (c w : M) : Prop :=
  sat (ext w (ext c Fin.elim0)) (positive flat (slot 0) (slot 1) 2)

theorem positiveAt (hw : WorldSpec W) (σ : Fin 11 → M) :
    sat σ (positive W (slot 9) (slot 10) 11) ↔ observed (σ 1) (σ 0) := by
  rw [localEq hw]
  simp only [observed,positive,atomic,propositional,binder,update,value,
    each,someF,arr,no,both,iffF,eitherF,eqn,less,Endpoint.Signs.get,sat_ex,sat_and,sat_iff,sat,
    flatSpec.dom,flatSpec.same,flatSpec.mem,sat_read,hitAt] <;> rfl

private theorem basePositive (hw : WorldSpec W) (σ : Fin 8 → M) :
    sat σ (positive W (slot 6) (slot 7) 8) ↔ observed (σ 1) (σ 0) := by
  rw [localEq hw]
  simp only [observed,positive,atomic,propositional,binder,update,value,
    each,someF,arr,no,both,iffF,eitherF,eqn,less,Endpoint.Signs.get,sat_ex,sat_and,sat_iff,sat,
    flatSpec.dom,flatSpec.same,flatSpec.mem,sat_read,hitAt] <;> rfl

theorem truthAt (σ : Fin 7 → M) : sat σ truth ↔ ∀ w, observed (σ 0) w := by
  have spec : WorldSpec (bottom (slot 4) (slot 3)) := interiorSpec _
  simp only [truth,holds,each,arr,sat]
  exact ⟨fun h w => (basePositive spec (ext w σ)).mp
    (h w (assigned spec _ _)),fun h w _ => (basePositive spec (ext w σ)).mpr (h w)⟩

private theorem allAt (hw : WorldSpec W) (σ : Fin 10 → M) :
    sat σ (holds W (slot 9) 10) ↔ ∀ w, observed (σ 0) w := by
  simp only [holds,each,arr,sat]
  exact ⟨fun h w => (positiveAt hw (ext w σ)).mp
    (h w (assigned hw _ _)),fun h w _ => (positiveAt hw (ext w σ)).mpr (h w)⟩

private def mid := frameAt (slot 4) (slot 3) (slot 8) (slot 7)

theorem higherOf (σ : Fin 10 → M) (small : le (σ 1) (add (σ 2) (num 2)))
    (h : ∀ w, observed (σ 0) w) : sat σ (higher (slot 8) (slot 9) 10) := by
  simp only [higher,eitherF,arr,no,both,sat,sat_and]
  intro _ low
  rcases small with below | eq
  · exact ⟨below,(allAt (interiorSpec mid) σ).mpr h⟩
  · exact (low ⟨eq,(allAt (oldSpec ambient) σ).mpr h⟩).elim

theorem ofHigher (σ : Fin 10 → M) (h : sat σ (higher (slot 8) (slot 9) 10)) :
    ∀ w, observed (σ 0) w := by
  simp only [higher,eitherF,arr,no,both,sat,sat_and] at h
  apply Classical.byContradiction
  intro n
  exact n ((allAt (interiorSpec mid) σ).mp (h
    (fun hi => n ((allAt (baseSpec ambient) σ).mp hi.2))
    (fun lo => n ((allAt (oldSpec ambient) σ).mp lo.2))).2)

end LTF.LD
