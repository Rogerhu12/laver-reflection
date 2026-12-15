import LTF.CHOICE.LiftRuleOrder
import LTF.CHOICE.LiftSeriesDef

namespace LTF.CHOICE.Lift.Indexed
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT Iteration
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

structure Data (w : World M X) where
  history : X
  level : M → X → Prop
  shift : X → X → Prop

namespace Data
variable (d : Data w)

def order (i : M) (a b : X) :=
  ∃ c z, d.level i c ∧ Reads w.mem d.history c z ∧ OP w.mem a b z

def member (i : M) (x : X) :=
  ∃ a b, d.order i a b ∧ w.mem x a

def below (i : M) (x y : X) :=
  ∃ a b, d.order i a b ∧ Reads w.mem b x y

def prefixAt (i : M) (x y : X) :=
  ∃ c, d.level i c ∧ Stock.Trim w.mem c x y

def master (i : M) :=
  ∃ q, d.member (S i) q ∧ ∀ t p,
    d.member (S i) t → d.member i p → d.below (S i) t q →
    (∃ x, d.prefixAt i t x ∧ d.below i x p) →
    ∀ u, d.member (S i) u → d.below (S i) u t →
      ∃ v, d.member (S i) v ∧ d.below (S i) v u ∧
        ∃ z, d.shift p z ∧ d.below (S i) v z

structure Coded : Prop where
  level : Definable₂ (fun i j => d.level i (w.read j))
  shift : Definable₂ (fun i j => d.shift (w.read i) (w.read j))

theorem trimDef (w : World M X) : Definable₃ (fun i x y =>
    Stock.Trim w.mem (w.read i) (w.read x) (w.read y)) := by
  simp only [Definable₃,Stock.Trim,GroundCode.allRead w,GroundCode.exRead w]
  apply dp_all
  apply dp_iff
  · apply app₂ w.memDef <;> definable
  apply dp_and
  · apply app₂ w.memDef <;> definable
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ w.memDef <;> definable
  apply app₃ (GroundCode.pairDef w) <;> definable

namespace Coded
variable {d} (h : d.Coded)
include h

theorem orderDef :
    Definable₃ (fun i a b => d.order i (w.read a) (w.read b)) := by
  simp only [Definable₃,order,GroundCode.exRead w]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₂ h.level <;> definable
  apply dp_and
  · apply app₂ (GroundCode.readsDef w d.history) <;> definable
  apply app₃ (GroundCode.pairDef w) <;> definable

theorem memberDef : Definable₂ (fun i x => d.member i (w.read x)) := by
  simp only [Definable₂,member,GroundCode.exRead w]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₃ h.orderDef <;> definable
  apply app₂ w.memDef <;> definable

theorem belowDef : Definable₃ (fun i x y => d.below i (w.read x) (w.read y)) := by
  simp only [Definable₃,below,Reads,GroundCode.exRead w]
  apply dp_ex
  apply dp_ex
  apply dp_and
  · apply app₃ h.orderDef <;> definable
  apply dp_ex
  apply dp_and
  · apply app₂ w.memDef <;> definable
  apply app₃ (GroundCode.pairDef w) <;> definable

theorem prefixDef : Definable₃ (fun i x y => d.prefixAt i (w.read x) (w.read y)) := by
  simp only [Definable₃,prefixAt,GroundCode.exRead w]
  apply dp_ex
  apply dp_and
  · apply app₂ h.level <;> definable
  apply app₃ (trimDef w) <;> definable

end Coded
#print axioms Coded.belowDef
end Data
end LTF.CHOICE.Lift.Indexed
