import LTF.CHOICE.TapeMasterTest
import LTF.CHOICE.OrbitRead

namespace LTF.CHOICE.Orbit
open G A.Model DESCENT TOP3.Separator Collapse
variable {M X Z : Type} [Ops M] [IsPA M] {w : World M X} {k : w.NumberOps}
  {d m : M} (O : Orbit w k d)
open Lift Lift.Iteration

def masterData (f : O.Layer d) : Lift.Indexed.Data (O.model (le_refl _)) where
  history := f
  level i x := Reads w.mem O.u (k.number i) x.val
  shift x y := Reads w.mem O.f x.val y.val

theorem quoteLayer :
    Definable₂ (fun i j => ((O.model (le_refl _)).read i).val = w.read j) := by
  have e := O.D.inclusionDef _ (O.omega (le_refl d))
  simp only [O.named] at e
  exact e

theorem masterCoded (f : O.Layer d) : (O.masterData f).Coded := by
  let U := O.model (le_refl d)
  constructor
  · have eq (i j : M) : (O.masterData f).level i (U.read j) ↔
        ∃ a b, w.Digit i a ∧ (U.read j).val = w.read b ∧ Reads w.mem O.u (w.read a) (w.read b) := by
      constructor
      · intro h
        obtain ⟨a,q⟩ := k.total i
        exact ⟨a,w.quote (U.read j).val,q,(w.read_quote _).symm,
          by rw [w.read_quote,← k.value q]; exact h⟩
      rintro ⟨a,b,q,l,t⟩
      rw [← k.value q,← l] at t
      exact t
    change Definable₂ (fun i j => (O.masterData f).level i (U.read j))
    simp only [Definable₂,eq]
    apply dp_ex
    apply dp_ex
    exact dp_and (app₂ w.digitDef (dt_var 2) (dt_var 1))
      (dp_and (app₂ O.quoteLayer (dt_var 3) (dt_var 0))
        (app₂ (GroundCode.readsDef w O.u) (dt_var 1) (dt_var 0)))
  have eq (i j : M) : (O.masterData f).shift (U.read i) (U.read j) ↔
      ∃ a b, (U.read i).val = w.read a ∧ (U.read j).val = w.read b ∧
        Reads w.mem O.f (w.read a) (w.read b) := by
    constructor
    · intro h
      exact ⟨w.quote (U.read i).val,w.quote (U.read j).val,(w.read_quote _).symm,
        (w.read_quote _).symm,by rw [w.read_quote,w.read_quote]; exact h⟩
    rintro ⟨a,b,k,l,t⟩
    rw [← k,← l] at t
    exact t
  change Definable₂ (fun i j => (O.masterData f).shift (U.read i) (U.read j))
  simp only [Definable₂,eq]
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ O.quoteLayer (dt_var 2) (dt_var 1))
    (dp_and (app₂ O.quoteLayer (dt_var 3) (dt_var 0))
      (app₂ (GroundCode.readsDef w O.f) (dt_var 1) (dt_var 0)))

#print axioms masterCoded
end LTF.CHOICE.Orbit
