import LTF.DESCENT.Initial
import LTF.TOP3.Critical

/-! The induction predicate is a fixed formula with one parameter.
It asserts that a natural value exists and that the graph has exactly
this value, even when tested against arbitrary objects. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
  {t x y i j z : X} {b : X → X → Prop} {d : X → X → X → Prop}

def OneValue (r : X → X → Prop) (p : X → Prop) : Prop :=
  ∃ z, InOmega r z ∧ ∀ v, p v ↔ v = z

def valueFormula (g : Ternary) : Scoped 2 :=
  existsF (conj (natural 2) (univ (equivF (g 1 0 3) (eq 3 2))))

theorem valueAt {r : X → X → Prop} (g : Ternary)
    (law : ∀ θ : Nat → X, Holds r θ (g (j := 4) 1 0 3).body ↔ d (θ 1) (θ 0) (θ 3))
    (θ : Nat → X) :
    Holds r θ (valueFormula g).body ↔ OneValue r (d (θ 1) (θ 0)) := by
  simp only [valueFormula,holds_ex,holds_conj,holds_natural,holds_univ,holds_equiv,law,holds_eq]
  <;> rfl

theorem valueRepresented (g : Ternary)
    (law : ∀ θ : Nat → X, Holds w.mem θ (g (j := 4) 1 0 3).body ↔ d (θ 1) (θ 0) (θ 3))
    (x : X) : w.Represented (fun y => OneValue w.mem (d x y)) := by
  let e := w.put (num 0) (num 1) x
  refine ⟨_,e,num 0,wfNumeral (valueFormula g).body,?_⟩
  intro y
  rw [World.atSlot,w.standard,w.changeAt,valueAt g law]
  change OneValue w.mem (d (w.value e (num 1)) y) ↔ _
  rw [show w.value e (num 1) = x from w.here _ _ _]

theorem recRange {r : X → X → Prop} (h : RecGraph r b d x i z) : InOmega r z := by
  obtain ⟨_,_,f,fn,_,_,p,hp,e⟩ := h
  obtain ⟨k,u,_,hu,pair⟩ := fn.1 p hp
  have eq := (G.op_unique (r := r) (p := p) (x := i) (y := z)
    (a := k) (b := u) e pair).2
  exact eq.symm ▸ hu

#print axioms valueRepresented
end LTF.DESCENT.Ambient
