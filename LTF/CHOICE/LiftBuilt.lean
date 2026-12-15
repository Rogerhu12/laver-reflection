import LTF.CHOICE.LiftBuild

/-! The tested name is always legal. For a directed family with a
small prefix carrier it contains every contribution. The two statements
require different hypotheses, as in the successor step of the lift. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {π : Projection P.order Q.order}
  {tail old q d k w : X} {A : Parameters X} {H : Q.Cond → Prop}

theorem Captures.functional {C : Q.Context H} {token : X} {U : C.Universe}
    (h : Captures C D i token U) : Functional D i := by
  intro p m n hm hn
  obtain ⟨x,u,_⟩ := h.read p
  exact h.agree p p x x m n u u rfl hm hn

namespace Construction
variable (B : Construction D A old tail q) (C : Q.Context H)
include B

theorem legal (empty : Apart r old tail) (l : r i tail) (a : Route D i π)
    (params : Params A r i d k w) (m : Reads r q i v)
    (reg : Regular C.mem (C.eval d)) :
    Condition C.mem (C.eval d) (C.eval k) (C.eval w) (C.eval v) := by
  obtain ⟨n,hit⟩ := B.packet.2.1 i l
  obtain ⟨stage,test⟩ := B.record l a params hit
  by_cases gate : (D.withGate B.checked).On H i
  · have eq : C.eval v = C.eval n := C.extensional fun x =>
      ((B.join.unionWhenOn C empty l stage m gate) x).trans ((B.rawValue C l a hit) x).symm
    rw [eq]
    exact (test C).mp gate
  have none (x : C.Universe) (e : C.mem x (C.eval v)) : False :=
    gate ((B.join.evaluated C.rows empty l stage m C.gen.toFilter (evaluatedBy C) x).mp e).1
  refine ⟨fun x h => (none x h).elim,?_,?_⟩
  · rintro x y z ⟨p,h,_⟩ _
    exact (none p h).elim
  intro h _
  have nonempty : ∃ b, C.mem b (C.eval d) := Classical.byContradiction
    (fun e => reg.limit.2.1 (fun x m => e ⟨x,m⟩))
  obtain ⟨b,low⟩ := nonempty
  refine ⟨b,low,?_⟩
  rintro j x _ ⟨y,p,e,_⟩
  exact (none p e).elim

theorem contains (empty : Apart r old tail) (l : r i tail) (a : Route D i π)
    (params : Params A r i d k w) (m : Reads r q i v)
    (s : Sets C.mem) (reg : Regular C.mem (C.eval d))
    (inc : Increasing C D π i) (one : Functional D i)
    (typed : ∀ t, D.Values π H i C.eval t → Condition C.mem (C.eval d) (C.eval k) (C.eval w) t)
    (small : Short C.mem (C.eval d) (D.Values π H i C.eval))
    (p : P.Cond) (hp : π.project H p) (y : X) (e : D.Label i p y) :
    ∀ z, C.mem z (C.eval y) → C.mem z (C.eval v) := by
  obtain ⟨n,hit⟩ := B.packet.2.1 i l
  obtain ⟨stage,test⟩ := B.record l a params hit
  have gate := (test C).mpr (Short.legal s reg (B.rawValue C l a hit) small typed
    (compatibility C inc one typed))
  exact B.join.contains C empty l stage m gate p hp y e

theorem containsAt {token : X} {U j h : C.Universe} (empty : Apart r old tail)
    (l : r i tail) (a : Route D i π)
    (params : Params A r i d k w) (m : Reads r q i v)
    (s : Sets C.mem) (reg : Regular C.mem (C.eval d))
    (inc : Increasing C D π i)
    (typed : ∀ t, D.Values π H i C.eval t → Condition C.mem (C.eval d) (C.eval k) (C.eval w) t)
    (ground : Sets r) (capture : Captures C D i token U)
    (low : C.mem j (C.eval d)) (inj : Injects C.mem h U j)
    (p : P.Cond) (hp : π.project H p) (y : X) (e : D.Label i p y) :
    ∀ z, C.mem z (C.eval y) → C.mem z (C.eval v) := by
  have c : Captures C (D.withGate B.always) i token U := ⟨capture.read,capture.agree⟩
  exact B.contains C empty l a params m s reg inc capture.functional typed
    (Captures.short (D := D.withGate B.always) C c ground s (B.raw l a) low inj) p hp y e

end Construction

#print axioms Construction.legal
#print axioms Construction.containsAt
end LTF.CHOICE.Lift
