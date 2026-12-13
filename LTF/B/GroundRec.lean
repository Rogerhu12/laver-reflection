import LTF.B.GraphSub
import LTF.B.Ground

/-!
# Numeral instances of a primitive recursion graph

For each external numeral k we build a derivation in the PA calculus.
The bit table remains a bound variable of the object language. The Lean
induction assembles one application of its closure hypothesis per step.
-/
namespace LTF.B.Raw
open Laver.Arith Internal

def Computes (f : A) : Prop :=
  ∀ {n : Nat} {Γ : Context n} (x : Nat),
    Proof Γ (f.graph (.num x) (.num (f.run x)))

variable {n : Nat} {Γ : Context n}

theorem graph_input (f : A) {x x' y : Term n}
    (he : Proof Γ (.eq x x')) (hp : Proof Γ (f.graph x y)) :
    Proof Γ (f.graph x' y) := by
  have h := Proof.replace (f.graph (.var 0) y.lift) he
  simp only [Form.inst, A.sub_graph, plug_term] at h
  exact h hp

theorem graph_output (f : A) {x y y' : Term n}
    (he : Proof Γ (.eq y y')) (hp : Proof Γ (f.graph x y)) :
    Proof Γ (f.graph x y') := by
  have h := Proof.replace (f.graph x.lift (.var 0)) he
  simp only [Form.inst, A.sub_graph, plug_term] at h
  exact h hp

theorem mark_index {s i j z : Term n}
    (he : Proof Γ (.eq i j)) (hp : Proof Γ (mark s i z)) :
    Proof Γ (mark s j z) := by
  have h := Proof.replace (mark s.lift (.var 0) z.lift) he
  simp only [Form.inst, sub_mark, plug_term] at h
  exact h hp

theorem use_rule (f : A) {s x i : Term n} (z w : Term n)
    (h : Proof Γ (rule f.graph s x i)) :
    Proof Γ (advance f.graph s x i z w) := by
  have h' := (h.spec z).spec w
  simp only [Form.inst, sub_advance f.stable, up_term, plug_term] at h'
  change Proof Γ (advance f.graph s x i (z.lift.sub (.plug w)) w) at h'
  rw [plug_term] at h'
  exact h'

theorem take_rule (f : A) {s x b k i : Term n}
    (h : Proof Γ (closed f.graph s x b k)) (hi : Proof Γ (Order.le i k)) :
    Proof Γ (rule f.graph s x i) := by
  have h' := h.snd.spec i
  simp only [Form.inst, Form.sub, Order.sub_le, sub_rule f.stable, plug_term] at h'
  exact h'.mp hi

theorem stepArg_num (x i z : Nat) :
    Proof Γ (.eq (stepArg (.num x) (.num i) (.num z)) (.num (cons x (cons i z)))) :=
  ground_eq (stepArg (.num x) (.num i) (.num z)) Fin.elim0

theorem rec_at (f : A) (hf : Computes f) (x b k : Nat) (s : Term n)
    (h : Proof Γ (closed f.graph s (.num x) (.num b) (.num k)))
    (i : Nat) (hi : i ≤ k) :
    Proof Γ (mark s (.num i) (.num (recN f x b i))) := by
  induction i with
  | zero => exact h.fst
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have r := take_rule f h (le_num hi')
    let z := recN f x b i
    let w := recN f x b (i+1)
    have t := use_rule f (.num z) (.num w) r
    have hz : Proof Γ (f.graph (stepArg (.num x) (.num i) (.num z)) (.num w)) :=
      graph_input f (Order.flipEq (stepArg_num x i z)) (hf (cons x (cons i z)))
    exact mark_index (Order.flipEq (.base (.numeral i))) ((t.mp (ih hi')).mp hz)

theorem computes_rec (f : A) (hf : Computes f) (x b k : Nat) :
    Proof Γ (recGraph f.graph (.num x) (.num b) (.num k) (.num (recN f x b k))) :=
  .gen (.intro (rec_at f hf x b k (.var 0) (.here _ _) k (Nat.le_refl _)))

end LTF.B.Raw
