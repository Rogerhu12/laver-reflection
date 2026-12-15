import LTF.CHOICE.Scope
import LTF.CHOICE.LiftCompute

/-! Construct all stages below an arbitrary ground length in a
single history. At a transitive level the same history computes the
final stage as well. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable (D : Policy P)

def Run (f t : X) := Recursion.History r D.Compute f ∧ Recursion.TotalAt r f t

theorem run (S : Base r) (t : X) : ∃ f, Run D f t :=
  Recursion.merge S (D.rule S.toSets) (fun i _ => Recursion.recursion S (D.rule S.toSets) i)

variable {D}

theorem Run.result (h : Run D f t) (m : r i t) : ∃ a b, D.Result i f a b := by
  obtain ⟨y,e⟩ := h.2 i m
  obtain ⟨a,b,_,k⟩ := (h.1 i y e).2
  exact ⟨a,b,k⟩

theorem Run.entry (h : Run D f t) (m : r i t) (S : Sets r) (d : D.Result i f a b) :
    ∀ y, Reads r f i y ↔ OP r a b y := by
  obtain ⟨z,k⟩ := h.2 i m
  intro y
  constructor
  · intro e
    obtain ⟨p,o⟩ := S.rows.op a b
    rwa [D.unique S (h.1 i y e).2 (show D.Compute i f p from ⟨a,b,o,d⟩)]
  intro o
  rw [← D.unique S (h.1 i z k).2 (show D.Compute i f y from ⟨a,b,o,d⟩)]
  exact k

theorem Run.final (h : Run D f t) (S : Base r) (d : D.Result t f a b)
    (o : OP r a b z) : Recursion.Computes r D.Compute t z :=
  Recursion.extend S (D.rule S.toSets) h.1 h.2 ⟨a,b,o,d⟩

theorem Run.agree (h : Run D f t) (k : Run D g t) (S : Base r) :
    Recursion.SameAt r t f g := by
  intro i m z
  constructor
  · intro u
    obtain ⟨v,e⟩ := k.2 i m
    rwa [Recursion.agree S (D.rule S.toSets) h.1 k.1 u e]
  intro e
  obtain ⟨v,u⟩ := h.2 i m
  rwa [Recursion.agree S (D.rule S.toSets) k.1 h.1 e u]

theorem runFormula (D : Policy P) (S : Sets r) : Formula r (Run D) := by
  intro Δ instScope f t hf ht
  unfold Run Recursion.TotalAt
  apply TypedPure.both (Recursion.historyPure (D.rule S) hf)
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk ht))
  apply TypedPure.ex
  exact TypedPure.reads (.wk (.wk hf)) (.wk .top) .top

#print axioms run
#print axioms Run.final
end LTF.CHOICE.Lift.Iteration
