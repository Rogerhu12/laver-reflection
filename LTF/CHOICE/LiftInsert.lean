import LTF.CHOICE.LiftVacancy
import LTF.CHOICE.CollapseColumn

/-! Legality of a written mark. We compare the evaluated name with
a single legal insertion in the smaller extension. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P Q : Poset r} {H : P.Cond → Prop}
  {b d k l i j c β x y u v n t : X} {S : Base r}

theorem smallerCondition (h : Collapse.Condition r d k l v)
    (sub : ∀ p, r p u → r p v) : Collapse.Condition r d k l u := by
  refine ⟨fun p e => h.typed p (sub p e),?_,?_⟩
  · rintro x y z ⟨a,b,c⟩ ⟨a',b',c'⟩
    exact h.one x y z ⟨a,sub a b,c⟩ ⟨a',sub a' b',c'⟩
  intro f m
  obtain ⟨a,g,k⟩ := h.small f m
  refine ⟨a,g,?_⟩
  rintro i x e ⟨y,p,b,o⟩
  exact k i x e ⟨y,p,sub p b,o⟩

theorem Attach.legal {G : Q.Cond → Prop} (C : Q.Context G) {m a : X} {p : Q.Cond}
    (h : Attach r n (Q.checkName S a) p.val m) (o : OP r u x a)
    (good : Collapse.Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval n))
    (reg : Collapse.Regular C.mem (C.eval d))
    (key : C.mem (C.check S u) (C.eval k))
    (allowed : Reads C.mem (C.eval l) (C.check S u) (C.check S x))
    (empty : G p → ¬ Collapse.Located C.mem (C.eval n) (C.check S u)) :
    Collapse.Condition C.mem (C.eval d) (C.eval k) (C.eval l) (C.eval m) := by
  by_cases g : G p
  · have B := Poset.sets C S.toSets
    obtain ⟨w,t,b,z,e,q⟩ := good.insert B reg key allowed (empty g)
    apply smallerCondition t
    intro y v
    rcases (Attach.value C (p := p) h y).mp v with j|⟨_,rfl⟩
    · exact b y j
    change C.mem (C.check S a) w
    rwa [B.pairEq ((C.initial S).pair_up o) q]
  apply smallerCondition good
  intro y v
  exact ((Attach.value C (p := p) h y).mp v).resolve_right (fun m => g m.1)

#print axioms Attach.legal
end LTF.CHOICE.Lift
