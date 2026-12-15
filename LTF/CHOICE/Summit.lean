import LTF.CHOICE.DirectOrbit
import LTF.CHOICE.LiftAction

/-! Extend the partial shift arbitrarily off the smaller rank. Every
application to an order or one of its conditions will come with a
proof that the argument belongs to the smaller rank. -/
namespace LTF.CHOICE.Orbit
open G A.Model DESCENT Syntax Lift.Iteration
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d i : M} (O : Orbit w k (S d))

abbrev inclTop : O.Layer d → O.Layer (S d) :=
  O.embed (le_of_lt (lt_succ_self d)) (le_refl _)

structure Shift where
  send : O.Layer d → O.Layer (S d)
  tv : Collapse.TVMap (O.rel d) (O.rel (S d)) send
  read : ∀ x, Reads w.mem O.f x.val (send x).val
  graph : Collapse.Restricted (O.rel d) (O.rel (S d)) O.inclTop send
  full : O.Layer (S d) → O.Layer (S d)
  agree : ∀ x, full (O.inclTop x) = send x

theorem shiftExists : Nonempty O.Shift := by
  have l := lt_succ_self d
  obtain ⟨g,e,q⟩ := O.shift l
  have h (x : O.Layer (S d)) : ∃ y, ∀ a, O.inclTop a = x → y = g a := by
    by_cases u : ∃ a, O.inclTop a = x
    · obtain ⟨a,rfl⟩ := u
      exact ⟨g a,fun b k => congrArg g (Subtype.ext (congrArg (fun v : O.Layer (S d) => v.val) k.symm))⟩
    exact ⟨x,fun b k => (u ⟨b,k⟩).elim⟩
  exact ⟨⟨g,e.asTV (O.omega (le_of_lt l)),q,O.layerRestriction l g e q,
    fun x => Classical.choose (h x),fun a => Classical.choose_spec (h _) a rfl⟩⟩

namespace Shift
variable {O} (J : O.Shift)

theorem step (l : lt i d) :
    ∃ z, O.inclTop z = O.levelIn (lt_trans l (lt_succ_self d)) (le_refl _) ∧
      J.send z = O.levelIn (lt_succ.mpr (succ_le_of_lt l)) (le_refl _) := by
  let z := O.levelIn l (le_of_lt (lt_succ_self d))
  refine ⟨z,rfl,Subtype.ext ?_⟩
  exact Collapse.single O.E.maps (J.read z) (O.step i (lt_trans l (lt_succ_self d)))

theorem moved {x y : O.Layer (S d)}
    (h : ∃ z, O.inclTop z = x ∧ J.send z = y) : Reads w.mem O.f x.val y.val := by
  obtain ⟨z,rfl,rfl⟩ := h
  exact J.read z

variable {P Q : Poset (O.rel (S d))} {a b : O.Layer (S d)}

abbrev Acts (P Q : Poset (O.rel (S d))) (a b : O.Layer (S d)) :=
  Action (O.rel d) O.inclTop J.send J.full P Q a b

theorem actionGraph (E : J.Acts P Q a b) :
    ∃ g, ∀ (p : P.Cond) y, Reads (O.rel (S d)) g p.val y ↔ (E.image p).val = y := by
  obtain ⟨v,k,_⟩ := E.carrier
  obtain ⟨g,r⟩ := J.graph v
  refine ⟨g,?_⟩
  intro p y
  have m : O.rel (S d) p.val (O.inclTop v) := by rw [k]; exact p.property
  obtain ⟨z,l⟩ := E.initial.down v p.val m
  change Reads _ _ _ _ ↔ J.full p.val = y
  rw [← l,J.agree]
  rw [← l] at m
  exact r z ((E.initial.edge _ _).mpr m) y

theorem onCondition (E : J.Acts P Q a b) (p : P.Cond) :
    Reads w.mem O.f p.val.val (E.image p).val.val := by
  obtain ⟨z,l⟩ := E.source p
  exact J.moved ⟨z,l,by change J.send z = J.full p.val; rw [← l,J.agree]⟩

#print axioms onCondition
end Shift
end LTF.CHOICE.Orbit
