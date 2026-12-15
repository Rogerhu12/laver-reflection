import LTF.CHOICE.CodeColumns
import LTF.CHOICE.CollapseGround

namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {i j k l m : Nat}

theorem Coded.injects : Coded (fun r a => Collapse.Injects r (a i) (a j) (a k)) := by
  unfold Collapse.Injects
  apply Coded.both Coded.maps
  code_logic

theorem Coded.small : Coded (fun r a => Collapse.Small r (a i) (a j) (a k)) := by
  unfold Collapse.Small Collapse.Located
  apply Coded.all
  apply Coded.imp Coded.injects
  code_logic

theorem Coded.compatible : Coded (fun r a => Collapse.Compatible r (a i) (a j)) := by
  unfold Collapse.Compatible
  code_logic

theorem Coded.condition :
    Coded (fun r a => Collapse.Condition r (a i) (a j) (a k) (a l)) := by
  refine Coded.congr (P := fun r a =>
    (∀ p, r p (a l) → ∃ x y, r x (a j) ∧ Reads r (a k) x y ∧ OP r x y p) ∧
      Collapse.Compatible r (a l) (a l) ∧ Collapse.Small r (a i) (a j) (a l)) ?_ ?_
  · apply Coded.both _ (Coded.both Coded.compatible Coded.small)
    code_logic
  exact fun _ _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.typed,h.one,h.small⟩⟩

def Presentation (r : X → X → Prop) (d K L b g : X) :=
  (∀ p, r p b ↔ Collapse.Condition r d K L p) ∧
    ∀ p q, r p b → r q b → (Reads r g p q ↔ Sub r q p)

theorem Coded.presentation :
    Coded (fun r a => Presentation r (a i) (a j) (a k) (a l) (a m)) := by
  unfold Presentation
  apply Coded.both
  · apply Coded.all
    exact Coded.iff' Coded.mem Coded.condition
  apply Coded.all
  apply Coded.all
  apply Coded.imp Coded.mem
  apply Coded.imp Coded.mem
  exact Coded.iff' Coded.reads Coded.sub

theorem presentsIff {P : Poset r} {d K L : X} :
    Presentation r d K L P.base P.graph ↔ Collapse.Presents r d K L P := by
  exact ⟨fun h => ⟨h.1,fun p q => h.2 _ _ p.property q.property⟩,
    fun h => ⟨h.carrier,fun p q m n => h.order ⟨p,m⟩ ⟨q,n⟩⟩⟩

theorem Presentation.ordered {d K L b g : X} (h : Presentation r d K L b g) :
    Lift.Iteration.Ordered r b g := by
  refine ⟨fun x m => (h.2 x x m m).mpr (fun _ t => t),?_⟩
  intro x y z a c e u v
  exact (h.2 x z a e).mpr fun w m => (h.2 x y a c).mp u w ((h.2 y z c e).mp v w m)

#print axioms Coded.presentation
end LTF.CHOICE.Syntax
