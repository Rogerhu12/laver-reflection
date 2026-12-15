import LTF.CHOICE.PureCode
import LTF.CHOICE.Check
import LTF.CHOICE.LiftTrace

/-! Arithmetic codes for the actual quotient and its ground embedding.
The generic is used only through its arithmetic trace on representatives. -/
namespace LTF.CHOICE.Poset.Context
open A.Model G DESCENT RULES GroundCode
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {P : Poset w.mem}
  {H : P.Cond → Prop} (C : P.Context H) (d : Definable (Lift.Trace w H))

theorem traceExists (R : X → Prop) :
    (∃ p : P.Cond, H p ∧ R p.val) ↔ ∃ i, Lift.Trace w H i ∧ R (w.read i) := by
  constructor
  · rintro ⟨p,h,t⟩
    exact ⟨w.quote p.val,⟨p,h,(w.read_quote _).symm⟩,by rwa [w.read_quote]⟩
  rintro ⟨i,⟨p,h,e⟩,t⟩
  exact ⟨p,h,by rwa [e]⟩

include d in
theorem quotientEq : Definable₂ (fun i j => C.eval (w.read i) = C.eval (w.read j)) := by
  have a (i j : M) : C.eval (w.read i) = C.eval (w.read j) ↔
      ∃ p, Lift.Trace w H p ∧ P.Equates (w.read p) (w.read i) (w.read j) :=
    C.eq_eval.trans (traceExists (w := w) (P := P) (H := H)
      (fun u => P.Equates u (w.read i) (w.read j)))
  simp only [Definable₂,a]
  apply dp_ex
  exact dp_and (app₁ d (dt_var 0))
    (app₃ (pureThree w P.pureEquates) (dt_var 0) (dt_var 1) (dt_var 2))

include d in
theorem quotientEdge : Definable₂ (fun i j => C.mem (C.eval (w.read i)) (C.eval (w.read j))) := by
  have a (i j : M) : C.mem (C.eval (w.read i)) (C.eval (w.read j)) ↔
      ∃ p, Lift.Trace w H p ∧ P.Hits (w.read j) (w.read p) (w.read i) :=
    (C.activeAt _ _).trans (traceExists (w := w) (P := P) (H := H)
      (fun u => P.Hits (w.read j) u (w.read i)))
  simp only [Definable₂,a]
  apply dp_ex
  exact dp_and (app₁ d (dt_var 0))
    (app₃ (pureThree w P.hitsDef) (dt_var 2) (dt_var 0) (dt_var 1))

include d in
theorem quotientCheck (B : Base w.mem) :
    Definable₂ (fun i j => C.check B (w.read i) = C.eval (w.read j)) := by
  have g : Definable₂ (fun i j => P.checkName B (w.read i) = w.read j) :=
    pureTwo w (R := fun x y => P.checkName B x = y) (P.checkDef B .top (.wk .root))
  have a (i j : M) : C.check B (w.read i) = C.eval (w.read j) ↔
      ∃ k, P.checkName B (w.read i) = w.read k ∧ C.eval (w.read k) = C.eval (w.read j) := by
    constructor
    · intro h
      exact ⟨w.quote (P.checkName B (w.read i)),(w.read_quote _).symm,
        by rw [w.read_quote]; exact h⟩
    rintro ⟨k,t,u⟩
    exact (congrArg C.eval t).trans u
  simp only [Definable₂,a]
  apply dp_ex
  exact dp_and (app₂ g (dt_var 1) (dt_var 0))
    (app₂ (C.quotientEq d) (dt_var 0) (dt_var 2))

noncomputable def names : Naming M C.Universe where
  read i := C.eval (w.read i)
  quote x := w.quote (Classical.choose (C.rep x))
  read_quote x := by rw [w.read_quote]; exact Classical.choose_spec (C.rep x)
  equality := C.quotientEq d

#print axioms quotientCheck
end LTF.CHOICE.Poset.Context
