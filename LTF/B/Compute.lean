import LTF.B.GroundRec
import LTF.B.Checked

/-! Numerical completeness for the graph compiler. Each run on fixed
numerals produces a Peano deduction. This lemma is used on the fixed
input, and on the zero case of the generator. -/
namespace LTF.B.Raw
open Laver.Arith Internal
variable {n : Nat} {Γ : Context n}

theorem unionL {p q : Form n} (h : Proof Γ p) : Proof Γ (unionF p q) :=
  .intro (.reductio ((h.more _).more _) ((Proof.here _ _).more _))
theorem unionR {p q : Form n} (h : Proof Γ q) : Proof Γ (unionF p q) :=
  .intro (h.more _)

theorem proj_num (fst : Bool) (x : Nat) :
    Proof Γ (proj fst (.num x) (.num ((if fst then hd else tl) x))) := by
  by_cases hx : x = 0
  · subst x
    cases fst <;> simp only [Bool.false_eq_true,↓reduceIte,hd_zero,tl_zero] <;>
      exact unionL (.pair (.refl _) (.refl _))
  · have h := pair_eq (Γ := Γ) (hd x) (tl x)
    rw [cons_hd_tl hx] at h
    cases fst
    · apply unionR
      exact Proof.exI (.num (hd x)) (Order.flipEq h)
    · apply unionR
      exact Proof.exI (.num (tl x)) (Order.flipEq h)

theorem minus_num (a b : Nat) :
    Proof Γ (minus (.num a) (.num b) (.num (a-b))) := by
  by_cases h : b ≤ a
  · have r := add_eq (Γ := Γ) (a-b) b
    rw [Nat.sub_add_cancel h] at r
    exact unionL r
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    exact unionR (.pair (.refl _) (le_num (by omega)))

theorem bind1 (a : A) (ha : Computes a) (x : Nat) (p : Form (n+1))
    (hp : Proof Γ (p.inst (.num (a.run x)))) :
    Proof Γ (bindOne a.graph (.num x) p) := by
  refine Proof.exI (.num (a.run x)) ?_
  simp only [Form.inst,Form.and,Form.sub,A.sub_graph]
  exact .pair (ha x) hp

theorem bind2 (a b : A) (ha : Computes a) (hb : Computes b) (x : Nat)
    (p : Form (n+2))
    (hp : Proof Γ ((p.sub (Sub.plug (.num (n := n) (a.run x))).up).inst (.num (b.run x)))) :
    Proof Γ (bindTwo a.graph b.graph (.num x) p) := by
  apply bind1 a ha
  rw [Form.inst,sub_bindOne b.stable]
  exact bind1 b hb x _ hp

theorem A.computes (a : A) : Computes a := by
  induction a with
  | id | lit => intro n Γ x; exact .refl _
  | hd a ha =>
    intro n Γ x
    simp only [A.graph,A.run_hd]
    apply bind1 a ha
    rw [Form.inst,sub_proj]
    exact proj_num true _
  | tl a ha =>
    intro n Γ x
    simp only [A.graph,A.run_tl]
    apply bind1 a ha
    rw [Form.inst,sub_proj]
    exact proj_num false _
  | pair a b ha hb =>
    intro n Γ x
    simp only [A.graph,A.run_pair]
    apply bind2 a b ha hb
    exact Order.flipEq (pair_eq _ _)
  | add a b ha hb =>
    intro n Γ x
    simp only [A.graph,A.run_add]
    apply bind2 a b ha hb
    exact Order.flipEq (add_eq _ _)
  | sub a b ha hb =>
    intro n Γ x
    simp only [A.graph,A.run_sub]
    apply bind2 a b ha hb
    rw [Form.inst,sub_minus,sub_minus]
    exact minus_num _ _
  | comp f g hf hg =>
    intro n Γ x
    simp only [A.graph,A.run_comp]
    apply bind1 g hg
    rw [Form.inst,A.sub_graph]
    exact hf _
  | ite a b c d ha hb hc hd =>
    intro n Γ x
    simp only [A.graph,A.run_ite]
    apply bind2 a b ha hb
    simp only [Form.inst,sub_branch,A.sub_graph,Term.lift,Term.sub,Sub.up,
      Sub.plug,Fin.cases_zero]
    by_cases h : a.run x = b.run x
    · rw [ite_eq_left h]
      exact unionL (.pair (show Proof Γ (.eq (.num (a.run x)) (.num (b.run x))) from
        by rw [h]; exact .refl _) (hc x))
    · rw [ite_eq_right h]
      exact unionR (.pair (ne_num h) (hd x))
  | prim a b f ha hb hf =>
    intro n Γ x
    simp only [A.graph,A.run_prim]
    apply bind2 a b ha hb
    rw [Form.inst,sub_recGraph f.stable,sub_recGraph f.stable]
    exact computes_rec f hf _ _ _

theorem A.ground (f : A) {x y : Nat} (h : f.run x = y) :
    Proof Γ (f.graph (.num x) (.num y)) := by
  rw [← h]
  exact f.computes x

theorem scan_num {d q : Nat} (h : Prf_TE d q = true) :
    Proof Γ ((verify embedding).graph (pairT (.num d) (.num q)) (.num 1)) :=
  graph_input _ (Order.flipEq (pair_eq d q)) ((verify embedding).ground
    ((verify_iff embedding d q).mpr h))

theorem checked_num (p : Tape) (a b : Fm) (h : check TE p a = true) :
    Proof Γ (checked (RecT.lit p b) (.num a.code)) :=
  .pair (scan_num ((Prf_code TE p a).trans h))
    (graph_output _ (Order.flipEq (pair_eq (width p) p.length))
      (Raw.meta.ground (meta_run p)))

end LTF.B.Raw
