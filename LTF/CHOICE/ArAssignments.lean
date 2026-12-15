import LTF.CHOICE.CommonOmega

namespace LTF.CHOICE
open LTF.A.Model LTF.DESCENT LTF.G LTF.CHOICE.Arithmetic
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {e f g h i z u : M} {x : X} {y : Y}

def Fixed (w : World M X) (h e f : M) :=
  ∀ i, lt i h → w.value f i = w.value e i

theorem Fixed.refl (w : World M X) (h e : M) : Fixed w h e e := fun _ _ => rfl

theorem Fixed.high (d : Fixed w h e f) (b : ¬ lt i h) (a : X) :
    Fixed w h e (w.put f i a) := by
  intro j hj
  have ne : j ≠ i := fun eq => b (eq ▸ hj)
  exact (w.other f a ne).trans (d j hj)

def Evaluates (w : World M X) (h e z u : M) (x : X) :=
  ∀ f, Fixed w h e f → (w.holds u f ↔ w.value f z = x)

namespace Comparison
variable (C : Comparison w v s)

def Aligned (h e f : M) :=
  ∀ i, lt i h → C.Linked (w.value e i) (v.value f i)

def Term (h z u : M) :=
  ∀ e f, C.Aligned h e f → ∃ x y, C.Linked x y ∧ Evaluates w h e z u x ∧ Evaluates v h f z u y

def Formula (h u : M) :=
  ∀ e f, C.Aligned h e f → (w.holds u e ↔ v.holds u f)

variable {C}

theorem Aligned.high (a : C.Aligned h e f) (b : ¬ lt i h) (x : X) (y : Y) :
    C.Aligned h (w.put e i x) (v.put f i y) := by
  intro j hj
  have ne : j ≠ i := fun eq => b (eq ▸ hj)
  rw [w.other _ _ ne,v.other _ _ ne]
  exact a j hj

theorem Aligned.next (a : C.Aligned h e f) (k : C.Linked x y) :
    C.Aligned (S h) (w.put e h x) (v.put f h y) := by
  intro j hj
  rcases lt_succ.mp hj with b|rfl
  · exact a.high (lt_irrefl h) x y j b
  rw [w.here,v.here]
  exact k

theorem Formula.closed (k : C.Formula (num 0) u) (m : v.Valid u) : w.Valid u :=
  fun e => (k e (num 0) (fun i h => (not_lt_zero i h).elim)).mpr (m _)

end Comparison
end LTF.CHOICE
