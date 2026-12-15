import LTF.A.DefTerm
import LTF.A.DropModel
import LTF.TOP3.Critical

/-! Arithmetic names for the ambient set structure. Multiple names may
represent the same object. No assumption identifies all of its natural
numbers with the integers of the ambient PA model. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]

structure Presentation (M X : Type) [Ops M] where
  read : M → X
  mem : X → X → Prop
  onto : ∀ x, ∃ a, read a = x
  sameDef : Definable₂ (fun a b => read a = read b)
  edgeDef : Definable₂ (fun a b => mem (read a) (read b))

namespace Presentation
variable (A : Presentation M X)

theorem allNames (P : X → Prop) : (∀ x, P x) ↔ ∀ a, P (A.read a) := by
  refine ⟨fun f a => f _,fun f x => ?_⟩
  obtain ⟨a,rfl⟩ := A.onto x
  exact f a

theorem someName (P : X → Prop) : (∃ x, P x) ↔ ∃ a, P (A.read a) := by
  refine ⟨?_,fun ⟨_,h⟩ => ⟨_,h⟩⟩
  rintro ⟨x,h⟩
  obtain ⟨a,rfl⟩ := A.onto x
  exact ⟨a,h⟩

theorem succDef : Definable₂ (fun a b => B.IsSucc A.mem (A.read a) (A.read b)) := by
  have E := A.edgeDef
  have Q := A.sameDef
  unfold Definable₂ B.IsSucc
  simp only [A.allNames]
  apply dp_all
  exact dp_iff (app₂ E (dt_var 0) (dt_var 2))
    (dp_or (app₂ E (dt_var 0) (dt_var 1)) (app₂ Q (dt_var 0) (dt_var 1)))

theorem emptyDef : Definable (fun a => ∀ x, ¬ A.mem x (A.read a)) := by
  unfold Definable
  simp only [A.allNames]
  apply dp_all
  exact dp_not (app₂ A.edgeDef (dt_var 0) (dt_var 1))

end Presentation

theorem dpGets {n : Nat} {t i x : (Fin n → M) → M}
    (a : DT t) (b : DT i) (c : DT x) :
    DP (fun σ => Gets (t σ) (i σ) (x σ)) := by
  have g : Definable₄ (fun t i x (_ : M) => Gets t i x) := by
    unfold Definable₄ Gets Drops DropClosed mark bit pair S
    definable
  exact app₄ (R := fun t i x (_ : M) => Gets t i x) (l := fun _ => num 0)
    g a b c (dt_const _)

#print axioms Presentation.succDef
#print axioms dpGets
end LTF.TOPBACK
