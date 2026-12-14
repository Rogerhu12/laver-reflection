import LTF.SUPPLY.BlankUnroll

/-! Read an arbitrary internal source variable in the terminal
positive assignment. Both list lengths and the index are internal. -/
namespace LTF.SUPPLY.Blank
open LTF.A.Model
open LTF.H6.Binders (Binds)
open LTF.H6.History (beta)

variable {M : Type} [Ops M] [IsPA M]

theorem Numerical.lookup {e a d v j l y : M} (h : Numerical e a d)
    (bound : Binds e d v) (depth : d = add j (S l)) (entry : Gets a j y) :
    H6.Diagonal.Lookup v (add l (num 3)) (beta y) := by
  have hj : lt j d := by
    rw [depth]
    exact lt_add_of_pos_right j (zero_lt_succ l)
  obtain ⟨x,hx⟩ := get_of_drop h.1 hj
  rw [← h.2.2 j hj x y hx entry]
  exact bound.2 j l depth x hx

#print axioms Numerical.lookup
end LTF.SUPPLY.Blank
