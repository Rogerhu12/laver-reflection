import LTF.U1.Readout

/-! Supply the exact specialized formula explicitly so that the
elaborator need not search by unfolding B's substitution algorithm. -/
namespace LTF.UD1.Inst
open LTF.C.Hilbert LTF.C.Hilbert.Formula

variable {Γ : List Formula} {i k : Nat} {p q : Formula}

def atName (d : Seq Γ (all i p)) (j : Nat) (s : p.allowed i j = true)
    (e : p.change i j = q) : Seq Γ q :=
  e ▸ d.inst j s

def atPair (d : Seq Γ (all i (all k p))) (j l : Nat)
    (n : k ≠ i) (s : (all k p).allowed i j = true)
    (t : (p.change i j).allowed k l = true) (e : (p.change i j).change k l = q) : Seq Γ q := by
  have a : Seq Γ (all k (p.change i j)) := by
    simpa only [change,ite_eq_right n] using d.inst j s
  exact atName a l t e

def substitute (a : Seq Γ (eq i k)) (d : Seq Γ p)
    (s : p.allowed i k = true) (e : p.change i k = q) : Seq Γ q :=
  e ▸ eqMove a d s

end LTF.UD1.Inst
