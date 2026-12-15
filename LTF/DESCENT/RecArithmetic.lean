import LTF.DESCENT.RecUnique

/-! The operands range over all the natural numbers of the given
world. The three conclusions use the recursion formulas in B.Translate
with their original order of inputs. -/
namespace LTF.DESCENT.Ambient
open LTF.A.Model LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}
  {t x y i j z : X} {b : X → X → Prop} {d : X → X → X → Prop}

variable (a : Ambient w)
include a

private theorem nextValue (hy : InOmega w.mem y) :
    OneValue w.mem (B.IsSucc w.mem y) := by
  obtain ⟨v,step⟩ := a.insert y y
  have hv : InOmega w.mem v := (TOP3.Critical.natural v).mpr
    (fun s base next => next y ((TOP3.Critical.natural y).mp hy s base next) v step)
  refine ⟨v,hv,fun u => ⟨fun h => a.ext u v (fun j => (h j).trans (step j).symm),?_⟩⟩
  rintro rfl
  exact step

theorem numeralValue (n : Nat) : OneValue w.mem (B.IsNum w.mem n) := by
  induction n with
  | zero =>
    obtain ⟨v,empty⟩ := a.emptyRow
    have hv : InOmega w.mem v := (TOP3.Critical.natural v).mpr (fun _ b _ => b v empty)
    refine ⟨v,hv,fun u => ⟨fun h => a.ext u v (fun j => iff_of_false (h j) (empty j)),?_⟩⟩
    rintro rfl
    exact empty
  | succ n ih =>
    obtain ⟨v,hv,only⟩ := ih
    obtain ⟨z,hz,step⟩ := a.nextValue hv
    refine ⟨z,hz,fun u => ⟨?_,fun h => ⟨v,(only v).mpr rfl,(step u).mpr h⟩⟩⟩
    rintro ⟨v',h',s⟩
    rw [(only v').mp h'] at s
    exact (step u).mp s

theorem addGraph (ind : G.InductiveSet w.mem t) (hx : InOmega w.mem x) (hy : InOmega w.mem y) :
    ∃ z, InOmega w.mem z ∧ ∀ v, AddGraph w.mem x y v ↔ v = z := by
  apply a.recGraph (b := Eq) (d := fun _ => B.IsSucc w.mem) ind hx hy addition
    (fun _ => holds_addition (m := 4) 1 0 3)
  · exact ⟨x,hx,rfl,fun _ _ eq => eq.symm⟩
  exact fun _ hu => (a.nextValue hu).naturalValue

theorem mulGraph (ind : G.InductiveSet w.mem t) (hx : InOmega w.mem x) (hy : InOmega w.mem y) :
    ∃ z, InOmega w.mem z ∧ ∀ v, MulGraph w.mem x y v ↔ v = z := by
  apply a.recGraph (b := fun _ => B.IsNum w.mem 0) (d := fun w' u => AddGraph w.mem u w')
    ind hx hy multiplication (fun _ => holds_multiplication (m := 4) 1 0 3)
  · exact (a.numeralValue 0).naturalValue
  exact fun _ hu => OneValue.naturalValue (a.addGraph ind hu hx)

theorem powGraph (ind : G.InductiveSet w.mem t) (hx : InOmega w.mem x) (hy : InOmega w.mem y) :
    ∃ z, InOmega w.mem z ∧ ∀ v, PowGraph w.mem x y v ↔ v = z := by
  apply a.recGraph (b := fun _ => B.IsNum w.mem 1) (d := fun w' u => MulGraph w.mem u w')
    ind hx hy exponentiation (fun _ => holds_exponentiation (m := 4) 1 0 3)
  · exact (a.numeralValue 1).naturalValue
  exact fun _ hu => OneValue.naturalValue (a.mulGraph ind hu hx)

#print axioms addGraph
#print axioms mulGraph
#print axioms powGraph
end LTF.DESCENT.Ambient
