import LTF.B.Arithmetic

/-!
# Substitution in arithmetic program graphs

Every helper commutes with simultaneous substitution. A body under one
or two local binders receives the corresponding lifted substitution.
-/
namespace LTF.B.Raw
open Laver.Arith Internal

abbrev Stable (g : {k : Nat} → Term k → Term k → Form k) : Prop :=
  ∀ {n m : Nat} (σ : Laver.Arith.Sub n m) (x y : Term n),
    (g x y).sub σ = g (x.sub σ) (y.sub σ)

variable {n m : Nat} {g h : {k : Nat} → Term k → Term k → Form k}

theorem sub_unionF (σ : Sub n m) (p q : Form n) :
    (unionF p q).sub σ = unionF (p.sub σ) (q.sub σ) := rfl

theorem sub_proj (σ : Sub n m) (fst : Bool) (u y : Term n) :
    (proj fst u y).sub σ = proj fst (u.sub σ) (y.sub σ) := by
  cases fst <;> simp only [proj, sub_unionF, Form.and, Form.ex, Form.sub,
    Bool.false_eq_true, ↓reduceIte, sub_pairT, up_term] <;> rfl

theorem sub_minus (σ : Sub n m) (a b y : Term n) :
    (minus a b y).sub σ = minus (a.sub σ) (b.sub σ) (y.sub σ) := by
  simp only [minus, sub_unionF, Form.and, Form.sub, Order.sub_le]
  rfl

theorem sub_mark (σ : Sub n m) (s i z : Term n) :
    (mark s i z).sub σ = mark (s.sub σ) (i.sub σ) (z.sub σ) := by
  rw [mark, Trace.sub_bit, sub_pairT]
  rfl

theorem sub_stepArg (σ : Sub n m) (x i z : Term n) :
    (stepArg x i z).sub σ = stepArg (x.sub σ) (i.sub σ) (z.sub σ) := rfl

theorem sub_advance (hg : Stable g) (σ : Sub n m) (s x i z w : Term n) :
    (advance g s x i z w).sub σ =
      advance g (s.sub σ) (x.sub σ) (i.sub σ) (z.sub σ) (w.sub σ) := by
  rw [advance, Form.sub, sub_mark, Form.sub, hg, sub_stepArg, sub_mark]
  rfl

theorem sub_rule (hg : Stable g) (σ : Sub n m) (s x i : Term n) :
    (rule g s x i).sub σ = rule g (s.sub σ) (x.sub σ) (i.sub σ) := by
  simp only [rule, Form.sub, sub_advance hg, up_term]
  rfl

theorem sub_closed (hg : Stable g) (σ : Sub n m) (s x b k : Term n) :
    (closed g s x b k).sub σ =
      closed g (s.sub σ) (x.sub σ) (b.sub σ) (k.sub σ) := by
  simp only [closed, Form.and, Form.sub, sub_mark, Order.sub_le, sub_rule hg, up_term]
  rfl

theorem sub_recGraph (hg : Stable g) (σ : Sub n m) (x b k y : Term n) :
    (recGraph g x b k y).sub σ =
      recGraph g (x.sub σ) (b.sub σ) (k.sub σ) (y.sub σ) := by
  simp only [recGraph, Form.sub, sub_closed hg, sub_mark, up_term]
  rfl

theorem sub_branch (σ : Sub n m) (a b : Term n) (p q : Form n) :
    (branch a b p q).sub σ = branch (a.sub σ) (b.sub σ) (p.sub σ) (q.sub σ) := rfl

theorem sub_bindOne (hg : Stable g) (σ : Sub n m) (x : Term n) (p : Form (n+1)) :
    (bindOne g x p).sub σ = bindOne g (x.sub σ) (p.sub σ.up) := by
  simp only [bindOne, Form.ex, Form.and, Form.sub, hg, up_term]
  rfl

theorem sub_bindTwo (hg : Stable g) (hh : Stable h) (σ : Sub n m)
    (x : Term n) (p : Form (n+2)) :
    (bindTwo g h x p).sub σ = bindTwo g h (x.sub σ) (p.sub σ.up.up) := by
  rw [bindTwo, sub_bindOne hg, sub_bindOne hh, up_term]
  rfl

theorem A.stable (a : A) : Stable a.graph := by
  induction a with
  | id | lit => intro n m σ x y; rfl
  | hd a ha | tl a ha =>
    intro n m σ x y
    simp only [A.graph, sub_bindOne ha, sub_proj, up_term]
    rfl
  | pair a b ha hb | add a b ha hb | sub a b ha hb =>
    intro n m σ x y
    simp only [A.graph, sub_bindTwo ha hb]
    simp only [Form.sub, sub_minus, up_term]
    rfl
  | ite a b c d ha hb hc hd =>
    intro n m σ x y
    simp only [A.graph, sub_bindTwo ha hb, sub_branch, hc, hd, up_term]
    rfl
  | comp f g hf hg =>
    intro n m σ x y
    simp only [A.graph, sub_bindOne hg, hf, up_term]
    rfl
  | prim a b f ha hb hf =>
    intro n m σ x y
    simp only [A.graph, sub_bindTwo ha hb, sub_recGraph hf, up_term]
    rfl

theorem A.sub_graph (a : A) {n m : Nat} (σ : Laver.Arith.Sub n m) (x y : Term n) :
    (a.graph x y).sub σ = a.graph (x.sub σ) (y.sub σ) :=
  a.stable σ x y

end LTF.B.Raw
